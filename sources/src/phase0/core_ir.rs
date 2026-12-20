//! Phase 0: Core IR Types, Total Return Semantics, Constant Folding, and Sound DCE.
//!
//! Corresponds directly to the mechanized Core Lean 4 developments in:
//! - `docs/verification-plan/phase0-implementation/Complete.lean` (`0 sorry`s)
//! - `docs/verification-plan/phase0-implementation/DCE-Complete.lean` (`0 sorry`s)
//! - `docs/verification-plan/demo/BugDemo.lean` (`0 sorry`s)

use std::collections::{HashMap, HashSet};

/// Runtime values in Phase 0 Core IR.
#[derive(Debug, Clone)]
pub enum Value {
    /// IEEE-754 double-precision number.
    Num(f64),
    /// Boolean truth value.
    Bool(bool),
}

impl Value {
    /// Bit-precise semantic observational equivalence (distinguishes `-0.0` from `+0.0`
    /// and equates `NaN` with `NaN`, matching Rattle's canonical `maybe_nan` model).
    pub fn sem_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Num(a), Self::Num(b)) => {
                if a.is_nan() && b.is_nan() {
                    true
                } else {
                    a.to_bits() == b.to_bits()
                }
            }
            (Self::Bool(a), Self::Bool(b)) => a == b,
            _ => false,
        }
    }
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        self.sem_eq(other)
    }
}

/// Phase 0 expressions.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    /// Numeric literal.
    NumLit(f64),
    /// Boolean literal.
    BoolLit(bool),
    /// Variable lookup.
    Var(String),
    /// Addition (`e1 + e2`).
    Add(Box<Expr>, Box<Expr>),
    /// Subtraction (`e1 - e2`).
    Sub(Box<Expr>, Box<Expr>),
    /// Multiplication (`e1 * e2`).
    Mul(Box<Expr>, Box<Expr>),
    /// Checked non-zero division (`e1 / e2`, traps when `e2 == 0.0` to model fallible ops).
    DivChecked(Box<Expr>, Box<Expr>),
    /// Strict equality (`===`).
    Eq(Box<Expr>, Box<Expr>),
    /// Conditional expression (`cond ? then_e : else_e`).
    Ite(Box<Expr>, Box<Expr>, Box<Expr>),
}

/// Phase 0 statements.
#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    /// No-op statement.
    Skip,
    /// Variable assignment (`x = e`).
    Assign(String, Expr),
    /// Sequential composition (`s1; s2`).
    Seq(Box<Stmt>, Box<Stmt>),
    /// Conditional branch (`if (cond) { then_s } else { else_s }`).
    If(Expr, Box<Stmt>, Box<Stmt>),
    /// Early or final return (`return e`).
    Ret(Expr),
}

/// Variable environment mapping names to runtime values.
pub type Env = HashMap<String, Value>;

/// Static type tag for infallibility checking in DCE.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticTy {
    /// Numeric value.
    Num,
    /// Boolean value.
    Bool,
}

/// Evaluate an expression in `env`, returning `None` on unbound variables, type errors, or traps.
pub fn eval(env: &Env, expr: &Expr) -> Option<Value> {
    match expr {
        Expr::NumLit(n) => Some(Value::Num(*n)),
        Expr::BoolLit(b) => Some(Value::Bool(*b)),
        Expr::Var(x) => env.get(x).cloned(),
        Expr::Add(e1, e2) => match (eval(env, e1)?, eval(env, e2)?) {
            (Value::Num(n1), Value::Num(n2)) => Some(Value::Num(n1 + n2)),
            _ => None,
        },
        Expr::Sub(e1, e2) => match (eval(env, e1)?, eval(env, e2)?) {
            (Value::Num(n1), Value::Num(n2)) => Some(Value::Num(n1 - n2)),
            _ => None,
        },
        Expr::Mul(e1, e2) => match (eval(env, e1)?, eval(env, e2)?) {
            (Value::Num(n1), Value::Num(n2)) => Some(Value::Num(n1 * n2)),
            _ => None,
        },
        Expr::DivChecked(e1, e2) => match (eval(env, e1)?, eval(env, e2)?) {
            (Value::Num(n1), Value::Num(n2)) if n2 != 0.0 => Some(Value::Num(n1 / n2)),
            _ => None,
        },
        Expr::Eq(e1, e2) => match (eval(env, e1)?, eval(env, e2)?) {
            (Value::Num(n1), Value::Num(n2)) => Some(Value::Bool(n1 == n2)),
            (Value::Bool(b1), Value::Bool(b2)) => Some(Value::Bool(b1 == b2)),
            _ => None,
        },
        Expr::Ite(cond, then_e, else_e) => match eval(env, cond)? {
            Value::Bool(true) => eval(env, then_e),
            Value::Bool(false) => eval(env, else_e),
            Value::Num(_) => None,
        },
    }
}

/// Execute `stmt`, evaluating `Stmt::Ret(e)` properly and short-circuiting subsequent statements
/// once a `Ret` value has been produced.
pub fn exec(env: &mut Env, stmt: &Stmt) -> Result<Option<Value>, String> {
    match stmt {
        Stmt::Skip => Ok(None),
        Stmt::Assign(x, e) => {
            let v = eval(env, e).ok_or_else(|| format!("Evaluation failed in assign to '{x}'"))?;
            env.insert(x.clone(), v);
            Ok(None)
        }
        Stmt::Seq(s1, s2) => {
            if let Some(ret_v) = exec(env, s1)? {
                return Ok(Some(ret_v));
            }
            exec(env, s2)
        }
        Stmt::If(cond, then_s, else_s) => match eval(env, cond) {
            Some(Value::Bool(true)) => exec(env, then_s),
            Some(Value::Bool(false)) => exec(env, else_s),
            _ => Err("Condition did not evaluate to a boolean".to_string()),
        },
        Stmt::Ret(e) => {
            let v =
                eval(env, e).ok_or_else(|| "Return expression evaluation failed".to_string())?;
            Ok(Some(v))
        }
    }
}

/// Run a closed Phase 0 statement from an empty environment and return its observable outcome.
pub fn run_program(stmt: &Stmt) -> Result<Option<Value>, String> {
    let mut env = Env::new();
    exec(&mut env, stmt)
}

/// Collect all variables referenced in `expr` into `out`.
fn collect_used_vars(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::NumLit(_) | Expr::BoolLit(_) => {}
        Expr::Var(x) => {
            out.insert(x.clone());
        }
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::DivChecked(a, b)
        | Expr::Eq(a, b) => {
            collect_used_vars(a, out);
            collect_used_vars(b, out);
        }
        Expr::Ite(c, t, e) => {
            collect_used_vars(c, out);
            collect_used_vars(t, out);
            collect_used_vars(e, out);
        }
    }
}

/// Infer static type of `expr` ONLY if `expr` is guaranteed pure and trap-free under `known_types`.
fn infer_infallible_type(known_types: &HashMap<String, StaticTy>, expr: &Expr) -> Option<StaticTy> {
    match expr {
        Expr::NumLit(_) => Some(StaticTy::Num),
        Expr::BoolLit(_) => Some(StaticTy::Bool),
        Expr::Var(x) => known_types.get(x).copied(),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            match (
                infer_infallible_type(known_types, a)?,
                infer_infallible_type(known_types, b)?,
            ) {
                (StaticTy::Num, StaticTy::Num) => Some(StaticTy::Num),
                _ => None,
            }
        }
        Expr::DivChecked(_, _) => None, // Can trap on zero divisor!
        Expr::Eq(a, b) => {
            let ta = infer_infallible_type(known_types, a)?;
            let tb = infer_infallible_type(known_types, b)?;
            if ta == tb {
                Some(StaticTy::Bool)
            } else {
                None
            }
        }
        Expr::Ite(c, t, e) => {
            if infer_infallible_type(known_types, c)? != StaticTy::Bool {
                return None;
            }
            let tt = infer_infallible_type(known_types, t)?;
            let te = infer_infallible_type(known_types, e)?;
            if tt == te {
                Some(tt)
            } else {
                None
            }
        }
    }
}

/// Forward static-type propagation followed by backward-liveness pure Dead Code Elimination.
///
/// Soundly handles:
/// 1. Left-nested `Seq(Seq(x = 1, y = 2), Ret(x))` via backward `live_after` threading;
/// 2. Potentially trapping dead expressions (`DivChecked` or unbound/ill-typed vars) via
///    `infer_infallible_type` — only assignments proven infallible are eliminated;
/// 3. Early returns (`Stmt::Ret`), after which trailing statements in a `Seq` are unreachable.
pub fn dce(stmt: &Stmt) -> Stmt {
    let mut init_types = HashMap::new();
    let annotated = prune_unreachable_and_type(&mut init_types, stmt);
    let (opt, _live_in) = dce_backward(&annotated, &HashSet::new());
    simplify_skips(&opt)
}

#[derive(Clone)]
enum TypedStmt {
    Skip,
    Assign {
        name: String,
        expr: Expr,
        infallible: bool,
    },
    Seq(Box<TypedStmt>, Box<TypedStmt>),
    If(Expr, Box<TypedStmt>, Box<TypedStmt>),
    Ret(Expr),
}

/// Returns `(typed_stmt, definitely_returns)`.
fn prune_unreachable_and_type(
    known_types: &mut HashMap<String, StaticTy>,
    stmt: &Stmt,
) -> TypedStmt {
    let (ts, _) = prune_inner(known_types, stmt);
    ts
}

fn prune_inner(known_types: &mut HashMap<String, StaticTy>, stmt: &Stmt) -> (TypedStmt, bool) {
    match stmt {
        Stmt::Skip => (TypedStmt::Skip, false),
        Stmt::Assign(x, e) => {
            let ty_opt = infer_infallible_type(known_types, e);
            if let Some(ty) = ty_opt {
                known_types.insert(x.clone(), ty);
            } else {
                // Unknown / potentially trapping or dynamically typed expression: do not assume type
                known_types.remove(x);
            }
            (
                TypedStmt::Assign {
                    name: x.clone(),
                    expr: e.clone(),
                    infallible: ty_opt.is_some(),
                },
                false,
            )
        }
        Stmt::Seq(s1, s2) => {
            let (t1, ret1) = prune_inner(known_types, s1);
            if ret1 {
                // Code after an unconditional `Ret` is dead unreachable code!
                (t1, true)
            } else {
                let (t2, ret2) = prune_inner(known_types, s2);
                (TypedStmt::Seq(Box::new(t1), Box::new(t2)), ret2)
            }
        }
        Stmt::If(c, ts, es) => {
            let mut kt_then = known_types.clone();
            let mut kt_else = known_types.clone();
            let (tt, rt) = prune_inner(&mut kt_then, ts);
            let (te, re) = prune_inner(&mut kt_else, es);
            // Intersect guaranteed types across non-returning branches
            let merged: HashMap<String, StaticTy> = match (rt, re) {
                (true, false) => kt_else,
                (false, true) => kt_then,
                _ => kt_then
                    .into_iter()
                    .filter(|(k, v)| kt_else.get(k) == Some(v))
                    .collect(),
            };
            *known_types = merged;
            (
                TypedStmt::If(c.clone(), Box::new(tt), Box::new(te)),
                rt && re,
            )
        }
        Stmt::Ret(e) => (TypedStmt::Ret(e.clone()), true),
    }
}

fn dce_backward(stmt: &TypedStmt, live_after: &HashSet<String>) -> (Stmt, HashSet<String>) {
    match stmt {
        TypedStmt::Skip => (Stmt::Skip, live_after.clone()),
        TypedStmt::Assign {
            name,
            expr,
            infallible,
        } => {
            if !live_after.contains(name) && *infallible {
                (Stmt::Skip, live_after.clone())
            } else {
                let mut live_before = live_after.clone();
                live_before.remove(name);
                collect_used_vars(expr, &mut live_before);
                (Stmt::Assign(name.clone(), expr.clone()), live_before)
            }
        }
        TypedStmt::Seq(s1, s2) => {
            let (s2_opt, live_mid) = dce_backward(s2, live_after);
            let (s1_opt, live_before) = dce_backward(s1, &live_mid);
            (Stmt::Seq(Box::new(s1_opt), Box::new(s2_opt)), live_before)
        }
        TypedStmt::If(cond, ts, es) => {
            let (ts_opt, live_t) = dce_backward(ts, live_after);
            let (es_opt, live_e) = dce_backward(es, live_after);
            let mut live_before: HashSet<String> = live_t.union(&live_e).cloned().collect();
            collect_used_vars(cond, &mut live_before);
            (
                Stmt::If(cond.clone(), Box::new(ts_opt), Box::new(es_opt)),
                live_before,
            )
        }
        TypedStmt::Ret(e) => {
            // Nothing after `Ret` executes, so only variables in `e` are live here!
            let mut live_before = HashSet::new();
            collect_used_vars(e, &mut live_before);
            (Stmt::Ret(e.clone()), live_before)
        }
    }
}

fn simplify_skips(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Seq(s1, s2) => {
            let a = simplify_skips(s1);
            let b = simplify_skips(s2);
            match (a, b) {
                (Stmt::Skip, other) | (other, Stmt::Skip) => other,
                (left, right) => Stmt::Seq(Box::new(left), Box::new(right)),
            }
        }
        Stmt::If(c, ts, es) => Stmt::If(
            c.clone(),
            Box::new(simplify_skips(ts)),
            Box::new(simplify_skips(es)),
        ),
        other => other.clone(),
    }
}

/// Bottom-up Constant Folding for Phase 0 expressions.
pub fn const_fold_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::NumLit(n) => Expr::NumLit(*n),
        Expr::BoolLit(b) => Expr::BoolLit(*b),
        Expr::Var(x) => Expr::Var(x.clone()),
        Expr::Add(e1, e2) => {
            let f1 = const_fold_expr(e1);
            let f2 = const_fold_expr(e2);
            match (&f1, &f2) {
                (Expr::NumLit(n1), Expr::NumLit(n2)) => Expr::NumLit(n1 + n2),
                _ => Expr::Add(Box::new(f1), Box::new(f2)),
            }
        }
        Expr::Sub(e1, e2) => {
            let f1 = const_fold_expr(e1);
            let f2 = const_fold_expr(e2);
            match (&f1, &f2) {
                (Expr::NumLit(n1), Expr::NumLit(n2)) => Expr::NumLit(n1 - n2),
                _ => Expr::Sub(Box::new(f1), Box::new(f2)),
            }
        }
        Expr::Mul(e1, e2) => {
            let f1 = const_fold_expr(e1);
            let f2 = const_fold_expr(e2);
            match (&f1, &f2) {
                (Expr::NumLit(n1), Expr::NumLit(n2)) => Expr::NumLit(n1 * n2),
                _ => Expr::Mul(Box::new(f1), Box::new(f2)),
            }
        }
        Expr::DivChecked(e1, e2) => {
            let f1 = const_fold_expr(e1);
            let f2 = const_fold_expr(e2);
            match (&f1, &f2) {
                (Expr::NumLit(n1), Expr::NumLit(n2)) if *n2 != 0.0 => Expr::NumLit(n1 / n2),
                _ => Expr::DivChecked(Box::new(f1), Box::new(f2)),
            }
        }
        Expr::Eq(e1, e2) => {
            let f1 = const_fold_expr(e1);
            let f2 = const_fold_expr(e2);
            match (&f1, &f2) {
                (Expr::NumLit(n1), Expr::NumLit(n2)) => Expr::BoolLit(n1 == n2),
                (Expr::BoolLit(b1), Expr::BoolLit(b2)) => Expr::BoolLit(b1 == b2),
                _ => Expr::Eq(Box::new(f1), Box::new(f2)),
            }
        }
        Expr::Ite(c, t, e) => {
            let fc = const_fold_expr(c);
            match fc {
                Expr::BoolLit(true) => const_fold_expr(t),
                Expr::BoolLit(false) => const_fold_expr(e),
                _ => Expr::Ite(
                    Box::new(fc),
                    Box::new(const_fold_expr(t)),
                    Box::new(const_fold_expr(e)),
                ),
            }
        }
    }
}

/// Bottom-up Constant Folding for Phase 0 statements.
pub fn const_fold(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Skip => Stmt::Skip,
        Stmt::Assign(x, e) => Stmt::Assign(x.clone(), const_fold_expr(e)),
        Stmt::Seq(s1, s2) => Stmt::Seq(Box::new(const_fold(s1)), Box::new(const_fold(s2))),
        Stmt::If(c, ts, es) => match const_fold_expr(c) {
            Expr::BoolLit(true) => const_fold(ts),
            Expr::BoolLit(false) => const_fold(es),
            fc => Stmt::If(fc, Box::new(const_fold(ts)), Box::new(const_fold(es))),
        },
        Stmt::Ret(e) => Stmt::Ret(const_fold_expr(e)),
    }
}

/// Combined Phase 0 verified optimization pipeline (`const_fold` followed by `dce`).
pub fn optimize_phase0(stmt: &Stmt) -> Stmt {
    dce(&const_fold(stmt))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn test_left_nested_seq_dce_regression() {
        // Regression test for BugDemo.naiveDce_breaks_left_nested_seq:
        // (x = 42; y = 7); return x
        let prog = Stmt::Seq(
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign("x".to_string(), Expr::NumLit(42.0))),
                Box::new(Stmt::Assign("y".to_string(), Expr::NumLit(7.0))),
            )),
            Box::new(Stmt::Ret(Expr::Var("x".to_string()))),
        );
        let opt = optimize_phase0(&prog);
        assert_eq!(run_program(&prog), Ok(Some(Value::Num(42.0))));
        assert_eq!(run_program(&opt), Ok(Some(Value::Num(42.0))));
    }

    #[test]
    fn test_trapping_dead_assignment_preserved_by_dce() {
        // Regression test for BugDemo.strengthReduceBuggy_unsound:
        // dead = 1 / 0; return 0  --> must STILL fail, never erase the trap!
        let prog = Stmt::Seq(
            Box::new(Stmt::Assign(
                "dead".to_string(),
                Expr::DivChecked(Box::new(Expr::NumLit(1.0)), Box::new(Expr::NumLit(0.0))),
            )),
            Box::new(Stmt::Ret(Expr::NumLit(0.0))),
        );
        let opt = optimize_phase0(&prog);
        assert!(run_program(&prog).is_err());
        assert!(run_program(&opt).is_err());
    }

    #[test]
    fn test_ret_evaluates_expression_and_short_circuits() {
        let prog = Stmt::Seq(
            Box::new(Stmt::Ret(Expr::Add(
                Box::new(Expr::NumLit(5.0)),
                Box::new(Expr::NumLit(9.0)),
            ))),
            Box::new(Stmt::Assign(
                "unreachable_trap".to_string(),
                Expr::DivChecked(Box::new(Expr::NumLit(1.0)), Box::new(Expr::NumLit(0.0))),
            )),
        );
        let opt = optimize_phase0(&prog);
        assert_eq!(run_program(&prog), Ok(Some(Value::Num(14.0))));
        assert_eq!(run_program(&opt), Ok(Some(Value::Num(14.0))));
    }

    fn arb_expr() -> impl Strategy<Value = Expr> {
        let leaf = prop_oneof![
            prop_oneof![
                Just(-0.0f64),
                Just(0.0f64),
                Just(f64::NAN),
                (-100i32..=100i32).prop_map(f64::from),
            ]
            .prop_map(Expr::NumLit),
            any::<bool>().prop_map(Expr::BoolLit),
            prop_oneof![
                Just("x".to_string()),
                Just("y".to_string()),
                Just("z".to_string()),
            ]
            .prop_map(Expr::Var),
        ];
        leaf.prop_recursive(3, 24, 3, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Expr::Add(Box::new(a), Box::new(b))),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Expr::Sub(Box::new(a), Box::new(b))),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Expr::Mul(Box::new(a), Box::new(b))),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Expr::DivChecked(Box::new(a), Box::new(b))),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Expr::Eq(Box::new(a), Box::new(b))),
                (inner.clone(), inner.clone(), inner).prop_map(|(c, t, e)| Expr::Ite(
                    Box::new(c),
                    Box::new(t),
                    Box::new(e)
                )),
            ]
        })
    }

    fn arb_stmt() -> impl Strategy<Value = Stmt> {
        let leaf = prop_oneof![
            Just(Stmt::Skip),
            (
                prop_oneof![
                    Just("x".to_string()),
                    Just("y".to_string()),
                    Just("z".to_string())
                ],
                arb_expr(),
            )
                .prop_map(|(v, e)| Stmt::Assign(v, e)),
            arb_expr().prop_map(Stmt::Ret),
        ];
        leaf.prop_recursive(3, 16, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Stmt::Seq(Box::new(a), Box::new(b))),
                (arb_expr(), inner.clone(), inner).prop_map(|(c, t, e)| Stmt::If(
                    c,
                    Box::new(t),
                    Box::new(e)
                )),
            ]
        })
    }

    proptest! {
        #[test]
        fn prop_const_fold_expr_preserves_eval(e in arb_expr(), vx in -50i32..=50i32, vy in -50i32..=50i32) {
            let mut env = Env::new();
            env.insert("x".to_string(), Value::Num(f64::from(vx)));
            env.insert("y".to_string(), Value::Bool(vy >= 0));
            let orig = eval(&env, &e);
            let folded = eval(&env, &const_fold_expr(&e));
            prop_assert_eq!(orig, folded);
        }

        #[test]
        fn prop_optimize_phase0_preserves_program_semantics(s in arb_stmt()) {
            let orig = run_program(&s);
            let folded = run_program(&const_fold(&s));
            let opt = run_program(&optimize_phase0(&s));
            prop_assert_eq!(&orig, &folded);
            prop_assert_eq!(orig.is_ok(), opt.is_ok());
            if let (Ok(v1), Ok(v2)) = (orig, opt) {
                prop_assert_eq!(v1, v2);
            }
        }
    }
}
