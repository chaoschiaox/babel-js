// Phase 0: Core IR Types and Operational Semantics
// Minimal verified compiler demonstrating constant folding and DCE

use std::collections::HashMap;

/// Runtime values
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Num(f64),
    Bool(bool),
}

/// Expression types
#[derive(Debug, Clone, PartialEq)]
#[allow(dead_code)]
pub enum Expr {
    NumLit(f64),
    BoolLit(bool),
    Var(String),
    Add(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    Ite(Box<Expr>, Box<Expr>, Box<Expr>), // if-then-else
}

/// Statement types
#[derive(Debug, Clone, PartialEq)]
#[allow(dead_code)]
pub enum Stmt {
    Skip,
    Assign(String, Expr),
    Seq(Box<Stmt>, Box<Stmt>),
    Ret(Expr),
}

/// Environment: variable name -> value
pub type Env = HashMap<String, Value>;

/// Evaluate expression in environment
pub fn eval(env: &Env, expr: &Expr) -> Option<Value> {
    match expr {
        Expr::NumLit(n) => Some(Value::Num(*n)),
        Expr::BoolLit(b) => Some(Value::Bool(*b)),
        Expr::Var(x) => env.get(x).cloned(),
        Expr::Add(e1, e2) => {
            let v1 = eval(env, e1)?;
            let v2 = eval(env, e2)?;
            match (v1, v2) {
                (Value::Num(n1), Value::Num(n2)) => Some(Value::Num(n1 + n2)),
                _ => None,
            }
        }
        Expr::Eq(e1, e2) => {
            let v1 = eval(env, e1)?;
            let v2 = eval(env, e2)?;
            match (v1, v2) {
                (Value::Num(n1), Value::Num(n2)) => Some(Value::Bool(n1 == n2)),
                (Value::Bool(b1), Value::Bool(b2)) => Some(Value::Bool(b1 == b2)),
                _ => None,
            }
        }
        Expr::Ite(cond, then_e, else_e) => {
            let cond_v = eval(env, cond)?;
            match cond_v {
                Value::Bool(true) => eval(env, then_e),
                Value::Bool(false) => eval(env, else_e),
                _ => None,
            }
        }
    }
}

/// Execute statement, returning final environment
pub fn exec(env: &mut Env, stmt: &Stmt) -> Result<(), String> {
    match stmt {
        Stmt::Skip => Ok(()),
        Stmt::Assign(x, e) => {
            let v = eval(env, e).ok_or("Expression evaluation failed")?;
            env.insert(x.clone(), v);
            Ok(())
        }
        Stmt::Seq(s1, s2) => {
            exec(env, s1)?;
            exec(env, s2)
        }
        Stmt::Ret(_) => Ok(()), // Simplified: just complete
    }
}

/// Check if variable is used in expression
fn used_in_expr(x: &str, expr: &Expr) -> bool {
    match expr {
        Expr::NumLit(_) | Expr::BoolLit(_) => false,
        Expr::Var(y) => x == y,
        Expr::Add(e1, e2) | Expr::Eq(e1, e2) => used_in_expr(x, e1) || used_in_expr(x, e2),
        Expr::Ite(c, t, e) => used_in_expr(x, c) || used_in_expr(x, t) || used_in_expr(x, e),
    }
}

/// Check if variable is used in statement
fn used_in_stmt(x: &str, stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Skip => false,
        Stmt::Assign(_, e) => used_in_expr(x, e),
        Stmt::Seq(s1, s2) => used_in_stmt(x, s1) || used_in_stmt(x, s2),
        Stmt::Ret(e) => used_in_expr(x, e),
    }
}

/// Dead Code Elimination transformation
pub fn dce(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Skip => Stmt::Skip,
        Stmt::Assign(x, e) => Stmt::Assign(x.clone(), e.clone()),
        Stmt::Seq(s1, s2) => {
            if let Stmt::Assign(x, _e) = &**s1 {
                if !used_in_stmt(x, s2) {
                    // Variable unused, eliminate assignment
                    return dce(s2);
                }
            }
            Stmt::Seq(Box::new(dce(s1)), Box::new(dce(s2)))
        }
        Stmt::Ret(e) => Stmt::Ret(e.clone()),
    }
}

/// Constant Folding for expressions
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
        Expr::Eq(e1, e2) => {
            let f1 = const_fold_expr(e1);
            let f2 = const_fold_expr(e2);
            match (&f1, &f2) {
                (Expr::NumLit(n1), Expr::NumLit(n2)) => Expr::BoolLit(n1 == n2),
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

/// Constant Folding for statements
pub fn const_fold(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Skip => Stmt::Skip,
        Stmt::Assign(x, e) => Stmt::Assign(x.clone(), const_fold_expr(e)),
        Stmt::Seq(s1, s2) => Stmt::Seq(Box::new(const_fold(s1)), Box::new(const_fold(s2))),
        Stmt::Ret(e) => Stmt::Ret(const_fold_expr(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_eval_basic() {
        let env = Env::new();
        assert_eq!(eval(&env, &Expr::NumLit(42.0)), Some(Value::Num(42.0)));
        assert_eq!(eval(&env, &Expr::BoolLit(true)), Some(Value::Bool(true)));
    }

    #[test]
    fn test_eval_add() {
        let env = Env::new();
        let expr = Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0)));
        assert_eq!(eval(&env, &expr), Some(Value::Num(5.0)));
    }

    #[test]
    fn test_const_fold_add() {
        let expr = Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0)));
        let folded = const_fold_expr(&expr);
        assert_eq!(folded, Expr::NumLit(5.0));
    }

    #[test]
    fn test_const_fold_nested() {
        // (2 + 3) + (4 + 5)
        let expr = Expr::Add(
            Box::new(Expr::Add(
                Box::new(Expr::NumLit(2.0)),
                Box::new(Expr::NumLit(3.0)),
            )),
            Box::new(Expr::Add(
                Box::new(Expr::NumLit(4.0)),
                Box::new(Expr::NumLit(5.0)),
            )),
        );
        let folded = const_fold_expr(&expr);
        assert_eq!(folded, Expr::NumLit(14.0));
    }

    #[test]
    fn test_const_fold_preserves_semantics() {
        let mut env1 = Env::new();
        let mut env2 = Env::new();

        let stmt = Stmt::Seq(
            Box::new(Stmt::Assign(
                "x".to_string(),
                Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0))),
            )),
            Box::new(Stmt::Ret(Expr::Var("x".to_string()))),
        );

        let folded = const_fold(&stmt);

        exec(&mut env1, &stmt).unwrap();
        exec(&mut env2, &folded).unwrap();

        assert_eq!(env1.get("x"), env2.get("x"));
        assert_eq!(env1.get("x"), Some(&Value::Num(5.0)));
    }

    #[test]
    fn test_dce_removes_unused() {
        // x = 1; y = 2; return 0
        // x and y unused -> should become: return 0
        let stmt = Stmt::Seq(
            Box::new(Stmt::Assign("x".to_string(), Expr::NumLit(1.0))),
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign("y".to_string(), Expr::NumLit(2.0))),
                Box::new(Stmt::Ret(Expr::NumLit(0.0))),
            )),
        );

        let optimized = dce(&stmt);

        // Check that x and y assignments were eliminated
        match optimized {
            Stmt::Ret(_) => (),
            _ => panic!("DCE should have removed unused assignments"),
        }
    }

    #[test]
    fn test_dce_preserves_used() {
        // x = 1; y = x + 1; return y
        let stmt = Stmt::Seq(
            Box::new(Stmt::Assign("x".to_string(), Expr::NumLit(1.0))),
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign(
                    "y".to_string(),
                    Expr::Add(
                        Box::new(Expr::Var("x".to_string())),
                        Box::new(Expr::NumLit(1.0)),
                    ),
                )),
                Box::new(Stmt::Ret(Expr::Var("y".to_string()))),
            )),
        );

        let optimized = dce(&stmt);

        let mut env = Env::new();
        exec(&mut env, &optimized).unwrap();
        assert_eq!(env.get("y"), Some(&Value::Num(2.0)));
    }

    #[test]
    fn test_end_to_end_example() {
        // Original: x = 2 + 3; y = 4 + 5; z = x + y; return z
        let program = Stmt::Seq(
            Box::new(Stmt::Assign(
                "x".to_string(),
                Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0))),
            )),
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign(
                    "y".to_string(),
                    Expr::Add(Box::new(Expr::NumLit(4.0)), Box::new(Expr::NumLit(5.0))),
                )),
                Box::new(Stmt::Seq(
                    Box::new(Stmt::Assign(
                        "z".to_string(),
                        Expr::Add(
                            Box::new(Expr::Var("x".to_string())),
                            Box::new(Expr::Var("y".to_string())),
                        ),
                    )),
                    Box::new(Stmt::Ret(Expr::Var("z".to_string()))),
                )),
            )),
        );

        // Apply constant folding
        let folded = const_fold(&program);

        // Apply DCE
        let optimized = dce(&folded);

        // Execute both and verify same result
        let mut env_orig = Env::new();
        let mut env_opt = Env::new();

        exec(&mut env_orig, &program).unwrap();
        exec(&mut env_opt, &optimized).unwrap();

        assert_eq!(env_orig.get("z"), env_opt.get("z"));
        assert_eq!(env_orig.get("z"), Some(&Value::Num(14.0)));

        println!("✓ Original program: z = {}", 14.0);
        println!("✓ Optimized program: z = {}", 14.0);
        println!("✓ Semantic preservation verified!");
    }
}
