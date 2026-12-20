//! Static type and subset verifier for Typed JavaScript programs.

use std::collections::HashMap;

use crate::frontend::ast::{JsBinOp, JsExpr, JsFunction, JsProgram, JsStmt, JsType, JsUnOp};

/// Structural type equality (allows named `type Point = { x: number, y: number }` to match
/// anonymous `{ x: number, y: number }` record literals).
pub fn types_compatible(expected: &JsType, actual: &JsType) -> bool {
    match (expected, actual) {
        (JsType::Number, JsType::Number)
        | (JsType::Boolean, JsType::Boolean)
        | (JsType::String, JsType::String)
        | (JsType::Void, JsType::Void) => true,
        (JsType::Array(a), JsType::Array(b)) => types_compatible(a, b),
        (JsType::Record { fields: f1, .. }, JsType::Record { fields: f2, .. }) => {
            f1.len() == f2.len()
                && f1.iter().all(|(k1, t1)| {
                    f2.iter()
                        .find(|(k2, _)| k1 == k2)
                        .map(|(_, t2)| types_compatible(t1, t2))
                        .unwrap_or(false)
                })
        }
        (
            JsType::Function {
                params: p1,
                ret: r1,
            },
            JsType::Function {
                params: p2,
                ret: r2,
            },
        ) => {
            p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2.iter())
                    .all(|(a, b)| types_compatible(a, b))
                && types_compatible(r1, r2)
        }
        _ => false,
    }
}

#[derive(Clone)]
struct BindingInfo {
    ty: JsType,
    mutable: bool,
}

/// Statically typecheck all top-level functions, closures, loops, arrays, and records in `prog`,
/// verifying that `main(): number` exists.
pub fn typecheck_program(prog: &JsProgram) -> Result<(), String> {
    let mut fn_env: HashMap<String, JsType> = HashMap::new();
    for f in &prog.functions {
        if fn_env.contains_key(&f.name) {
            return Err(format!("Duplicate function declaration '{}'", f.name));
        }
        let fty = JsType::Function {
            params: f.params.iter().map(|(_, t)| t.clone()).collect(),
            ret: Box::new(f.ret_ty.clone()),
        };
        fn_env.insert(f.name.clone(), fty);
    }

    match fn_env.get("main") {
        Some(JsType::Function { params, ret }) if params.is_empty() && **ret == JsType::Number => {}
        Some(_) => {
            return Err(
                "Entry function 'main' must have signature 'function main(): number'".to_string(),
            );
        }
        None => {
            return Err(
                "Program must define an entry function 'function main(): number'".to_string(),
            );
        }
    }

    for f in &prog.functions {
        check_function(f, &fn_env, &prog.type_aliases)?;
    }

    Ok(())
}

fn stmts_definitely_return(stmts: &[JsStmt]) -> bool {
    for st in stmts {
        match st {
            JsStmt::Return(_) => return true,
            JsStmt::Block(inner) if stmts_definitely_return(inner) => return true,
            JsStmt::If {
                then_branch,
                else_branch,
                ..
            } if stmts_definitely_return(then_branch) && stmts_definitely_return(else_branch) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn check_function(
    func: &JsFunction,
    fn_env: &HashMap<String, JsType>,
    aliases: &[crate::frontend::ast::TypeAlias],
) -> Result<(), String> {
    let mut scopes: Vec<HashMap<String, BindingInfo>> = vec![HashMap::new()];
    for (pname, pty) in &func.params {
        if *pty == JsType::Void {
            return Err(format!("Parameter '{pname}' cannot have type 'void'"));
        }
        if scopes[0].contains_key(pname) {
            return Err(format!(
                "Duplicate parameter name '{pname}' in function '{}'",
                func.name
            ));
        }
        scopes[0].insert(
            pname.clone(),
            BindingInfo {
                ty: canonicalize_record_type(pty, aliases),
                mutable: true,
            },
        );
    }
    let expected_ret = canonicalize_record_type(&func.ret_ty, aliases);
    check_stmts(&func.body, &mut scopes, fn_env, aliases, &expected_ret, 0)?;
    if expected_ret != JsType::Void && !stmts_definitely_return(&func.body) {
        return Err(format!(
            "Non-void function '{}' does not return a value on all control-flow paths",
            func.name
        ));
    }
    Ok(())
}

fn canonicalize_record_type(ty: &JsType, aliases: &[crate::frontend::ast::TypeAlias]) -> JsType {
    match ty {
        JsType::Array(inner) => JsType::Array(Box::new(canonicalize_record_type(inner, aliases))),
        JsType::Function { params, ret } => JsType::Function {
            params: params
                .iter()
                .map(|p| canonicalize_record_type(p, aliases))
                .collect(),
            ret: Box::new(canonicalize_record_type(ret, aliases)),
        },
        JsType::Record { name: None, fields } => {
            for alias in aliases {
                if types_compatible(&alias.ty, ty) {
                    return alias.ty.clone();
                }
            }
            JsType::Record {
                name: None,
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), canonicalize_record_type(v, aliases)))
                    .collect(),
            }
        }
        other => other.clone(),
    }
}

fn lookup_var<'a>(
    name: &str,
    scopes: &'a [HashMap<String, BindingInfo>],
) -> Option<&'a BindingInfo> {
    for scope in scopes.iter().rev() {
        if let Some(b) = scope.get(name) {
            return Some(b);
        }
    }
    None
}

fn check_stmts(
    stmts: &[JsStmt],
    scopes: &mut Vec<HashMap<String, BindingInfo>>,
    fn_env: &HashMap<String, JsType>,
    aliases: &[crate::frontend::ast::TypeAlias],
    expected_ret: &JsType,
    loop_depth: usize,
) -> Result<(), String> {
    for stmt in stmts {
        check_stmt(stmt, scopes, fn_env, aliases, expected_ret, loop_depth)?;
    }
    Ok(())
}

fn check_stmt(
    stmt: &JsStmt,
    scopes: &mut Vec<HashMap<String, BindingInfo>>,
    fn_env: &HashMap<String, JsType>,
    aliases: &[crate::frontend::ast::TypeAlias],
    expected_ret: &JsType,
    loop_depth: usize,
) -> Result<(), String> {
    match stmt {
        JsStmt::VarDecl {
            name,
            mutable,
            ty,
            init,
        } => {
            let init_ty = check_expr(init, ty.as_ref(), scopes, fn_env, aliases)?;
            if init_ty == JsType::Void {
                return Err(format!(
                    "Variable '{name}' cannot be initialized with a 'void' expression"
                ));
            }
            let final_ty = if let Some(decl_ty) = ty {
                let canon_decl = canonicalize_record_type(decl_ty, aliases);
                if !types_compatible(&canon_decl, &init_ty) {
                    return Err(format!(
                        "Type mismatch in declaration of '{name}': expected {canon_decl:?}, found {init_ty:?}"
                    ));
                }
                canon_decl
            } else {
                canonicalize_record_type(&init_ty, aliases)
            };
            if scopes.last().unwrap().contains_key(name) {
                return Err(format!(
                    "Cannot redeclare block-scoped variable '{name}' in the same scope"
                ));
            }
            scopes.last_mut().unwrap().insert(
                name.clone(),
                BindingInfo {
                    ty: final_ty,
                    mutable: *mutable,
                },
            );
            Ok(())
        }
        JsStmt::Assign { name, value } => {
            let b = lookup_var(name, scopes)
                .ok_or_else(|| format!("Assignment to undeclared variable '{name}'"))?
                .clone();
            if !b.mutable {
                return Err(format!("Cannot reassign 'const' variable '{name}'"));
            }
            let val_ty = check_expr(value, Some(&b.ty), scopes, fn_env, aliases)?;
            if !types_compatible(&b.ty, &val_ty) {
                return Err(format!(
                    "Type mismatch assigning to '{name}': expected {:?}, found {:?}",
                    b.ty, val_ty
                ));
            }
            Ok(())
        }
        JsStmt::IndexAssign {
            array,
            index,
            value,
        } => {
            let arr_ty = check_expr(array, None, scopes, fn_env, aliases)?;
            let idx_ty = check_expr(index, None, scopes, fn_env, aliases)?;
            if idx_ty != JsType::Number {
                return Err(format!("Array index must be number, found {idx_ty:?}"));
            }
            match arr_ty {
                JsType::Array(elem_ty) => {
                    let val_ty = check_expr(value, Some(&elem_ty), scopes, fn_env, aliases)?;
                    if !types_compatible(&elem_ty, &val_ty) {
                        return Err(format!(
                            "Array element type mismatch: expected {elem_ty:?}, found {val_ty:?}"
                        ));
                    }
                    Ok(())
                }
                other => Err(format!("Cannot index non-array type {other:?}")),
            }
        }
        JsStmt::MemberAssign {
            object,
            field,
            value,
        } => {
            let obj_ty = check_expr(object, None, scopes, fn_env, aliases)?;
            match obj_ty {
                JsType::Record { fields, .. } => {
                    let (_, fty) = fields
                        .iter()
                        .find(|(f, _)| f == field)
                        .ok_or_else(|| format!("Record has no field '{field}'"))?;
                    let val_ty = check_expr(value, Some(fty), scopes, fn_env, aliases)?;
                    if !types_compatible(fty, &val_ty) {
                        return Err(format!(
                            "Field '{field}' type mismatch: expected {fty:?}, found {val_ty:?}"
                        ));
                    }
                    Ok(())
                }
                other => Err(format!("Cannot assign field '{field}' on {other:?}")),
            }
        }
        JsStmt::ArrayPush { array, value } => {
            let arr_ty = check_expr(array, None, scopes, fn_env, aliases)?;
            match arr_ty {
                JsType::Array(elem_ty) => {
                    let val_ty = check_expr(value, Some(&elem_ty), scopes, fn_env, aliases)?;
                    if !types_compatible(&elem_ty, &val_ty) {
                        return Err(format!(
                            "Array.push type mismatch: expected {elem_ty:?}, found {val_ty:?}"
                        ));
                    }
                    Ok(())
                }
                other => Err(format!("Cannot call push on non-array {other:?}")),
            }
        }
        JsStmt::ConsoleLog(e) => {
            let ty = check_expr(e, None, scopes, fn_env, aliases)?;
            match ty {
                JsType::Number | JsType::Boolean | JsType::String => Ok(()),
                other => Err(format!(
                    "console.log in Typed JS subset requires number, boolean, or string, found {other:?}"
                )),
            }
        }
        JsStmt::ExprStmt(e) => {
            let _ = check_expr(e, None, scopes, fn_env, aliases)?;
            Ok(())
        }
        JsStmt::Block(inner) => {
            scopes.push(HashMap::new());
            let res = check_stmts(inner, scopes, fn_env, aliases, expected_ret, loop_depth);
            scopes.pop();
            res
        }
        JsStmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cty = check_expr(cond, None, scopes, fn_env, aliases)?;
            if cty != JsType::Boolean {
                return Err(format!("'if' condition must be boolean, found {cty:?}"));
            }
            scopes.push(HashMap::new());
            check_stmts(
                then_branch,
                scopes,
                fn_env,
                aliases,
                expected_ret,
                loop_depth,
            )?;
            scopes.pop();
            scopes.push(HashMap::new());
            check_stmts(
                else_branch,
                scopes,
                fn_env,
                aliases,
                expected_ret,
                loop_depth,
            )?;
            scopes.pop();
            Ok(())
        }
        JsStmt::While { cond, body } => {
            let cty = check_expr(cond, None, scopes, fn_env, aliases)?;
            if cty != JsType::Boolean {
                return Err(format!("'while' condition must be boolean, found {cty:?}"));
            }
            scopes.push(HashMap::new());
            let res = check_stmts(body, scopes, fn_env, aliases, expected_ret, loop_depth + 1);
            scopes.pop();
            res
        }
        JsStmt::For {
            init,
            cond,
            step,
            body,
        } => {
            scopes.push(HashMap::new());
            if let Some(init_s) = init {
                check_stmt(init_s, scopes, fn_env, aliases, expected_ret, loop_depth)?;
            }
            let cty = check_expr(cond, None, scopes, fn_env, aliases)?;
            if cty != JsType::Boolean {
                scopes.pop();
                return Err(format!("'for' condition must be boolean, found {cty:?}"));
            }
            if let Some(step_s) = step {
                check_stmt(step_s, scopes, fn_env, aliases, expected_ret, loop_depth)?;
            }
            check_stmts(body, scopes, fn_env, aliases, expected_ret, loop_depth + 1)?;
            scopes.pop();
            Ok(())
        }
        JsStmt::Break => {
            if loop_depth == 0 {
                Err("'break' used outside of loop".to_string())
            } else {
                Ok(())
            }
        }
        JsStmt::Continue => {
            if loop_depth == 0 {
                Err("'continue' used outside of loop".to_string())
            } else {
                Ok(())
            }
        }
        JsStmt::Return(None) => {
            if *expected_ret == JsType::Void {
                Ok(())
            } else {
                Err(format!(
                    "Empty 'return;' in function expecting {expected_ret:?}"
                ))
            }
        }
        JsStmt::Return(Some(e)) => {
            let rty = check_expr(e, Some(expected_ret), scopes, fn_env, aliases)?;
            if !types_compatible(expected_ret, &rty) {
                Err(format!(
                    "Return type mismatch: expected {expected_ret:?}, found {rty:?}"
                ))
            } else {
                Ok(())
            }
        }
    }
}

fn check_expr(
    expr: &JsExpr,
    hint: Option<&JsType>,
    scopes: &mut Vec<HashMap<String, BindingInfo>>,
    fn_env: &HashMap<String, JsType>,
    aliases: &[crate::frontend::ast::TypeAlias],
) -> Result<JsType, String> {
    match expr {
        JsExpr::Num(_) => Ok(JsType::Number),
        JsExpr::Bool(_) => Ok(JsType::Boolean),
        JsExpr::Str(_) => Ok(JsType::String),
        JsExpr::Ident(name) => {
            if let Some(b) = lookup_var(name, scopes) {
                Ok(b.ty.clone())
            } else if let Some(fty) = fn_env.get(name) {
                Ok(fty.clone())
            } else {
                Err(format!("Reference to undeclared identifier '{name}'"))
            }
        }
        JsExpr::Unary { op, expr: inner } => {
            let ity = check_expr(inner, None, scopes, fn_env, aliases)?;
            match op {
                JsUnOp::Neg | JsUnOp::BitNot => {
                    if ity != JsType::Number {
                        Err(format!("Numeric unary op requires number, found {ity:?}"))
                    } else {
                        Ok(JsType::Number)
                    }
                }
                JsUnOp::Not => {
                    if ity != JsType::Boolean {
                        Err(format!("Logical '!' requires boolean, found {ity:?}"))
                    } else {
                        Ok(JsType::Boolean)
                    }
                }
            }
        }
        JsExpr::Binary { op, lhs, rhs } => {
            let lty = check_expr(lhs, None, scopes, fn_env, aliases)?;
            let rty = check_expr(rhs, None, scopes, fn_env, aliases)?;
            match op {
                JsBinOp::Add => match (&lty, &rty) {
                    (JsType::Number, JsType::Number) => Ok(JsType::Number),
                    (JsType::String, JsType::String) => Ok(JsType::String),
                    _ => Err(format!(
                        "'+' requires (number, number) or (string, string), found ({lty:?}, {rty:?})"
                    )),
                },
                JsBinOp::Sub
                | JsBinOp::Mul
                | JsBinOp::Div
                | JsBinOp::Rem
                | JsBinOp::BitAnd
                | JsBinOp::BitOr
                | JsBinOp::BitXor
                | JsBinOp::Shl
                | JsBinOp::Shr
                | JsBinOp::UShr => {
                    if lty == JsType::Number && rty == JsType::Number {
                        Ok(JsType::Number)
                    } else {
                        Err(format!(
                            "Arithmetic/bitwise op {op:?} requires numbers, found ({lty:?}, {rty:?})"
                        ))
                    }
                }
                JsBinOp::Lt | JsBinOp::Le | JsBinOp::Gt | JsBinOp::Ge => {
                    if lty == JsType::Number && rty == JsType::Number {
                        Ok(JsType::Boolean)
                    } else {
                        Err(format!(
                            "Comparison {op:?} requires numbers, found ({lty:?}, {rty:?})"
                        ))
                    }
                }
                JsBinOp::StrictEq | JsBinOp::StrictNe => {
                    if matches!(lty, JsType::Void | JsType::Function { .. }) {
                        Err(format!(
                            "Strict equality is not supported on {lty:?} in Typed JS subset"
                        ))
                    } else if types_compatible(&lty, &rty) {
                        Ok(JsType::Boolean)
                    } else {
                        Err(format!(
                            "Strict equality requires matching types, found ({lty:?}, {rty:?})"
                        ))
                    }
                }
                JsBinOp::And | JsBinOp::Or => {
                    if lty == JsType::Boolean && rty == JsType::Boolean {
                        Ok(JsType::Boolean)
                    } else {
                        Err(format!(
                            "Logical op {op:?} requires booleans, found ({lty:?}, {rty:?})"
                        ))
                    }
                }
            }
        }
        JsExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            let cty = check_expr(cond, None, scopes, fn_env, aliases)?;
            if cty != JsType::Boolean {
                return Err(format!("Ternary condition must be boolean, found {cty:?}"));
            }
            let tty = check_expr(then_e, hint, scopes, fn_env, aliases)?;
            let ety = check_expr(else_e, hint, scopes, fn_env, aliases)?;
            if !types_compatible(&tty, &ety) {
                return Err(format!(
                    "Ternary branches must have matching types, found {tty:?} vs {ety:?}"
                ));
            }
            Ok(tty)
        }
        JsExpr::Call { callee, args } => {
            let cty = check_expr(callee, None, scopes, fn_env, aliases)?;
            match cty {
                JsType::Function { params, ret } => {
                    if params.len() != args.len() {
                        return Err(format!(
                            "Function expects {} arguments, found {}",
                            params.len(),
                            args.len()
                        ));
                    }
                    for (arg, expected_p) in args.iter().zip(params.iter()) {
                        let aty = check_expr(arg, Some(expected_p), scopes, fn_env, aliases)?;
                        if !types_compatible(expected_p, &aty) {
                            return Err(format!(
                                "Argument type mismatch: expected {expected_p:?}, found {aty:?}"
                            ));
                        }
                    }
                    Ok(*ret)
                }
                other => Err(format!("Cannot call non-function type {other:?}")),
            }
        }
        JsExpr::ArrayLit(elems) => {
            if elems.is_empty() {
                if let Some(JsType::Array(elem_ty)) = hint {
                    return Ok(JsType::Array(elem_ty.clone()));
                }
                return Err(
                    "Empty array literal '[]' requires an explicit Array<T> type annotation"
                        .to_string(),
                );
            }
            let first_ty = check_expr(&elems[0], None, scopes, fn_env, aliases)?;
            for el in &elems[1..] {
                let ety = check_expr(el, Some(&first_ty), scopes, fn_env, aliases)?;
                if !types_compatible(&first_ty, &ety) {
                    return Err(format!(
                        "Heterogeneous array literal: {first_ty:?} vs {ety:?}"
                    ));
                }
            }
            Ok(JsType::Array(Box::new(first_ty)))
        }
        JsExpr::RecordLit(fields) => {
            let mut typed_fields = Vec::new();
            let mut seen = std::collections::HashSet::new();
            for (fname, fexpr) in fields {
                if !seen.insert(fname.clone()) {
                    return Err(format!("Duplicate field '{fname}' in record literal"));
                }
                let fty = check_expr(fexpr, None, scopes, fn_env, aliases)?;
                if fty == JsType::Void {
                    return Err(format!("Record field '{fname}' cannot have type 'void'"));
                }
                typed_fields.push((fname.clone(), fty));
            }
            let anon = JsType::Record {
                name: None,
                fields: typed_fields,
            };
            Ok(canonicalize_record_type(&anon, aliases))
        }
        JsExpr::Index { array, index } => {
            let arr_ty = check_expr(array, None, scopes, fn_env, aliases)?;
            let idx_ty = check_expr(index, None, scopes, fn_env, aliases)?;
            if idx_ty != JsType::Number {
                return Err(format!("Array index must be number, found {idx_ty:?}"));
            }
            match arr_ty {
                JsType::Array(elem_ty) => Ok(*elem_ty),
                other => Err(format!("Cannot index non-array {other:?}")),
            }
        }
        JsExpr::Member { object, field } => {
            let obj_ty = check_expr(object, None, scopes, fn_env, aliases)?;
            match obj_ty {
                JsType::Array(_) | JsType::String if field == "length" => Ok(JsType::Number),
                JsType::Record { fields, .. } => fields
                    .into_iter()
                    .find(|(k, _)| k == field)
                    .map(|(_, t)| t)
                    .ok_or_else(|| format!("Unknown record field '{field}'")),
                other => Err(format!("Invalid property '{field}' on {other:?}")),
            }
        }
        JsExpr::ArrowFn {
            params,
            ret_ty,
            body,
        } => {
            scopes.push(HashMap::new());
            let mut canon_params = Vec::new();
            for (pname, pty) in params {
                if *pty == JsType::Void {
                    scopes.pop();
                    return Err(format!("Arrow parameter '{pname}' cannot have type 'void'"));
                }
                if scopes.last().unwrap().contains_key(pname) {
                    scopes.pop();
                    return Err(format!(
                        "Duplicate parameter name '{pname}' in arrow function"
                    ));
                }
                let cp = canonicalize_record_type(pty, aliases);
                scopes.last_mut().unwrap().insert(
                    pname.clone(),
                    BindingInfo {
                        ty: cp.clone(),
                        mutable: true,
                    },
                );
                canon_params.push(cp);
            }
            let canon_ret = canonicalize_record_type(ret_ty, aliases);
            let check_res = check_stmts(body, scopes, fn_env, aliases, &canon_ret, 0);
            scopes.pop();
            check_res?;
            if canon_ret != JsType::Void && !stmts_definitely_return(body) {
                return Err(
                    "Non-void arrow function does not return a value on all control-flow paths"
                        .to_string(),
                );
            }
            Ok(JsType::Function {
                params: canon_params,
                ret: Box::new(canon_ret),
            })
        }
    }
}
