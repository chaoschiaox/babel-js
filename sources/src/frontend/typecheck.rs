//! Static type and subset verifier for Typed JavaScript programs.

use std::collections::HashMap;

use crate::frontend::ast::{JsBinOp, JsExpr, JsFunction, JsProgram, JsStmt, JsType, JsUnOp};

/// Returns `true` when `e` carries an explicit declared nominal type (from a variable, call,
/// field projection, array indexing, or typed arrow expression).
pub(crate) fn expr_has_anchored_nominal(e: &JsExpr) -> bool {
    match e {
        JsExpr::Ident(n) => !matches!(n.as_str(), "NaN" | "Infinity"),
        JsExpr::Call { .. }
        | JsExpr::Member { .. }
        | JsExpr::Index { .. }
        | JsExpr::ArrowFn { .. } => true,
        JsExpr::ArrayLit(v) => v.iter().any(expr_has_anchored_nominal),
        JsExpr::RecordLit(fs) => fs.iter().any(|(_, fe)| expr_has_anchored_nominal(fe)),
        JsExpr::Ternary { then_e, else_e, .. } => {
            expr_has_anchored_nominal(then_e) || expr_has_anchored_nominal(else_e)
        }
        _ => false,
    }
}

/// Returns `true` when `e` is an unanchored structural literal (`[]`, `{...}`, or nested
/// ternary/array without any nominal anchor) that benefits from a peer type hint.
pub(crate) fn expr_needs_peer_hint(e: &JsExpr) -> bool {
    match e {
        JsExpr::ArrayLit(v) => {
            v.is_empty() || (!expr_has_anchored_nominal(e) && v.iter().any(expr_needs_peer_hint))
        }
        JsExpr::RecordLit(_) => !expr_has_anchored_nominal(e),
        JsExpr::Ternary { then_e, else_e, .. } => {
            !expr_has_anchored_nominal(e)
                && (expr_needs_peer_hint(then_e) || expr_needs_peer_hint(else_e))
        }
        _ => false,
    }
}

/// Returns `true` when `e` contains an unannotated empty array `[]` that CANNOT infer a concrete
/// element type on its own (`hint == None` fails!).
pub(crate) fn expr_has_untyped_empty_array(e: &JsExpr) -> bool {
    match e {
        JsExpr::ArrayLit(v) => v.is_empty() || v.iter().all(expr_has_untyped_empty_array),
        JsExpr::RecordLit(fs) => fs.iter().any(|(_, fe)| expr_has_untyped_empty_array(fe)),
        JsExpr::Ternary { then_e, else_e, .. } => {
            expr_has_untyped_empty_array(then_e) && expr_has_untyped_empty_array(else_e)
        }
        _ => false,
    }
}

/// Structural/nominal type compatibility: allows named `type Point = { x: number, y: number }`
/// to match anonymous `{ x: number, y: number }` record literals while keeping distinct named
/// record aliases (`Some("Point")` vs `Some("Size")`) nominally distinct for C++20/C# 13 parity.
pub fn types_compatible(expected: &JsType, actual: &JsType) -> bool {
    match (expected, actual) {
        (JsType::Number, JsType::Number)
        | (JsType::Boolean, JsType::Boolean)
        | (JsType::String, JsType::String)
        | (JsType::Void, JsType::Void) => true,
        (JsType::Array(a), JsType::Array(b)) => types_compatible(a, b),
        (
            JsType::Record {
                name: n1,
                fields: f1,
            },
            JsType::Record {
                name: n2,
                fields: f2,
            },
        ) => {
            if let (Some(a), Some(b)) = (n1, n2) {
                if a != b {
                    return false;
                }
            }
            f1.len() == f2.len()
                && f1.iter().all(|(k1, t1)| {
                    f2.iter()
                        .find(|(k2, _)| k1 == k2)
                        .map(|(_, t2)| types_compatible(t1, t2))
                        .unwrap_or(false)
                })
                && f2.iter().all(|(k2, t2)| {
                    f1.iter()
                        .find(|(k1, _)| k1 == k2)
                        .map(|(_, t1)| types_compatible(t1, t2))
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
    initialized: bool,
}

fn is_ecmascript_strict_reserved_word(name: &str) -> bool {
    matches!(
        name,
        "let"
            | "const"
            | "var"
            | "function"
            | "return"
            | "if"
            | "else"
            | "while"
            | "for"
            | "break"
            | "continue"
            | "true"
            | "false"
            | "null"
            | "undefined"
            | "eval"
            | "arguments"
            | "async"
            | "await"
            | "with"
            | "yield"
            | "delete"
            | "new"
            | "class"
            | "this"
            | "super"
            | "import"
            | "export"
            | "default"
            | "switch"
            | "case"
            | "try"
            | "catch"
            | "finally"
            | "throw"
            | "typeof"
            | "instanceof"
            | "in"
            | "do"
            | "debugger"
            | "void"
            | "implements"
            | "interface"
            | "package"
            | "private"
            | "protected"
            | "public"
            | "static"
    )
}

fn is_reserved_compiler_type_name(name: &str) -> bool {
    is_ecmascript_strict_reserved_word(name)
        || matches!(name, "number" | "boolean" | "string" | "Array")
        || name.starts_with("Cell_")
        || name.starts_with("Env_")
        || name.starts_with("AnonRec_")
        || name.starts_with("RecOrd_")
        || name.starts_with("CondPack_")
        || name.starts_with("__")
}

fn is_reserved_compiler_fn_or_var(name: &str) -> bool {
    is_ecmascript_strict_reserved_word(name)
        || name == "console"
        || name == "__env"
        || name == "NaN"
        || name == "Infinity"
        || name.starts_with("closure_fn_")
        || name.starts_with("fnwrap_")
        || name.starts_with("rec_ord_fn_")
        || name.starts_with("__babel_")
        || name.starts_with("__")
}

fn is_forbidden_record_field_name(field: &str) -> bool {
    field == "__proto__" || field.starts_with("__")
}

fn validate_type_well_formed(ty: &JsType, allow_top_void: bool) -> Result<(), String> {
    match ty {
        JsType::Number | JsType::Boolean | JsType::String => Ok(()),
        JsType::Void => {
            if allow_top_void {
                Ok(())
            } else {
                Err(
                    "'void' is only valid as a function return type, not as a value, array element, record field, or parameter type"
                        .to_string(),
                )
            }
        }
        JsType::Array(inner) => validate_type_well_formed(inner, false),
        JsType::Function { params, ret } => {
            if params.len() > 16 {
                return Err(format!(
                    "Function/closure type has {} parameters, exceeding verified 16-parameter target limit (.NET System.Func/Action maximum)",
                    params.len()
                ));
            }
            for p in params {
                validate_type_well_formed(p, false)?;
            }
            validate_type_well_formed(ret, true)
        }
        JsType::Record { fields, .. } => {
            let mut seen = std::collections::BTreeSet::new();
            for (fname, fty) in fields {
                if !seen.insert(fname.as_str()) {
                    return Err(format!("Duplicate field '{fname}' in record type"));
                }
                if is_forbidden_record_field_name(fname) {
                    return Err(format!(
                        "Record field '{fname}' is reserved or forbidden (ECMA-262 '__proto__' / '__*')"
                    ));
                }
                validate_type_well_formed(fty, false)?;
            }
            Ok(())
        }
    }
}

/// Statically typecheck all top-level functions, closures, loops, arrays, and records in `prog`,
/// verifying that `main(): number` exists.
pub fn typecheck_program(prog: &JsProgram) -> Result<(), String> {
    let mut alias_seen = HashMap::new();
    for al in &prog.type_aliases {
        if is_reserved_compiler_type_name(&al.name) {
            return Err(format!(
                "Type alias '{}' uses a reserved or keyword identifier",
                al.name
            ));
        }
        validate_type_well_formed(&al.ty, false)?;
        if alias_seen.insert(al.name.clone(), ()).is_some() {
            return Err(format!("Duplicate type alias '{}'", al.name));
        }
    }
    // Canonicalize nested anonymous record fields inside `type_aliases` to a fixed point!
    let canon_aliases = canonicalize_type_aliases_fixed_point(&prog.type_aliases);

    let mut fn_env: HashMap<String, JsType> = HashMap::new();
    for f in &prog.functions {
        if is_reserved_compiler_fn_or_var(&f.name) {
            return Err(format!(
                "Function name '{}' uses a reserved or keyword identifier",
                f.name
            ));
        }
        if fn_env.contains_key(&f.name) {
            return Err(format!("Duplicate function declaration '{}'", f.name));
        }
        if f.params.len() > 16 {
            return Err(format!(
                "Function '{}' has {} parameters, exceeding verified 16-parameter target limit",
                f.name,
                f.params.len()
            ));
        }
        for (_, pt) in &f.params {
            validate_type_well_formed(pt, false)?;
        }
        validate_type_well_formed(&f.ret_ty, true)?;
        let fty = JsType::Function {
            params: f
                .params
                .iter()
                .map(|(_, t)| canonicalize_record_type(t, &canon_aliases))
                .collect(),
            ret: Box::new(canonicalize_record_type(&f.ret_ty, &canon_aliases)),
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
        check_function(f, &fn_env, &canon_aliases)?;
    }

    Ok(())
}

fn js_stmts_have_top_break(stmts: &[JsStmt]) -> bool {
    for st in stmts {
        match st {
            JsStmt::Break => return true,
            JsStmt::Block(inner) if js_stmts_have_top_break(inner) => return true,
            JsStmt::If {
                then_branch,
                else_branch,
                ..
            } if js_stmts_have_top_break(then_branch) || js_stmts_have_top_break(else_branch) => {
                return true;
            }
            // `break` inside a nested loop exits the nested loop, not the outer `while (true)`!
            JsStmt::While { .. } | JsStmt::For { .. } => {}
            _ => {}
        }
    }
    false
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
            JsStmt::While {
                cond: JsExpr::Bool(true),
                body,
            }
            | JsStmt::For {
                cond: JsExpr::Bool(true),
                body,
                ..
            } if !js_stmts_have_top_break(body) => {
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
        if is_reserved_compiler_fn_or_var(pname) {
            return Err(format!(
                "Parameter '{pname}' in function '{}' uses a reserved or keyword identifier",
                func.name
            ));
        }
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
                initialized: true,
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

/// Iteratively canonicalize all nested anonymous record types inside `raw_aliases` until a fixed point
/// is reached so multi-level nested record aliases (`Top -> Mid -> Leaf`) resolve deterministically.
pub fn canonicalize_type_aliases_fixed_point(
    raw_aliases: &[crate::frontend::ast::TypeAlias],
) -> Vec<crate::frontend::ast::TypeAlias> {
    let mut cur = raw_aliases.to_vec();
    for _ in 0..=(raw_aliases.len() + 2) {
        let next: Vec<crate::frontend::ast::TypeAlias> = cur
            .iter()
            .map(|al| crate::frontend::ast::TypeAlias {
                name: al.name.clone(),
                ty: canonicalize_record_type(&al.ty, &cur),
            })
            .collect();
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

/// Resolve anonymous record types (including nested fields, arrays, and function types) against `aliases`.
pub fn canonicalize_record_type(
    ty: &JsType,
    aliases: &[crate::frontend::ast::TypeAlias],
) -> JsType {
    match ty {
        JsType::Array(inner) => JsType::Array(Box::new(canonicalize_record_type(inner, aliases))),
        JsType::Function { params, ret } => JsType::Function {
            params: params
                .iter()
                .map(|p| canonicalize_record_type(p, aliases))
                .collect(),
            ret: Box::new(canonicalize_record_type(ret, aliases)),
        },
        JsType::Record { name, fields } => {
            let canon_fields: Vec<(String, JsType)> = fields
                .iter()
                .map(|(k, v)| (k.clone(), canonicalize_record_type(v, aliases)))
                .collect();
            if name.is_none() {
                let anon_canon = JsType::Record {
                    name: None,
                    fields: canon_fields.clone(),
                };
                for alias in aliases {
                    if types_compatible(&alias.ty, &anon_canon) {
                        if let JsType::Record {
                            name: Some(al_name),
                            fields: al_fields,
                        } = &alias.ty
                        {
                            return JsType::Record {
                                name: Some(al_name.clone()),
                                fields: al_fields
                                    .iter()
                                    .map(|(k, v)| (k.clone(), canonicalize_record_type(v, aliases)))
                                    .collect(),
                            };
                        }
                        return alias.ty.clone();
                    }
                }
            }
            JsType::Record {
                name: name.clone(),
                fields: canon_fields,
            }
        }
        other => other.clone(),
    }
}

fn lookup_var<'a>(
    name: &str,
    scopes: &'a [HashMap<String, BindingInfo>],
) -> Result<Option<&'a BindingInfo>, String> {
    for scope in scopes.iter().rev() {
        if let Some(b) = scope.get(name) {
            if !b.initialized {
                return Err(format!(
                    "Cannot access block-scoped variable '{name}' before its initialization (Temporal Dead Zone)"
                ));
            }
            return Ok(Some(b));
        }
    }
    Ok(None)
}

fn hoist_block_var_decls_tdz(
    stmts: &[JsStmt],
    top_scope: &mut HashMap<String, BindingInfo>,
) -> Result<(), String> {
    for st in stmts {
        if let JsStmt::VarDecl { name, mutable, .. } = st {
            if is_reserved_compiler_fn_or_var(name) {
                return Err(format!(
                    "Variable '{name}' uses a reserved or keyword identifier"
                ));
            }
            if top_scope.contains_key(name) {
                return Err(format!(
                    "Cannot redeclare block-scoped variable '{name}' in the same scope"
                ));
            }
            top_scope.insert(
                name.clone(),
                BindingInfo {
                    ty: JsType::Void,
                    mutable: *mutable,
                    initialized: false,
                },
            );
        }
    }
    Ok(())
}

fn check_stmts(
    stmts: &[JsStmt],
    scopes: &mut Vec<HashMap<String, BindingInfo>>,
    fn_env: &HashMap<String, JsType>,
    aliases: &[crate::frontend::ast::TypeAlias],
    expected_ret: &JsType,
    loop_depth: usize,
) -> Result<(), String> {
    hoist_block_var_decls_tdz(stmts, scopes.last_mut().unwrap())?;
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
            if is_reserved_compiler_fn_or_var(name) {
                return Err(format!(
                    "Variable '{name}' uses a reserved or keyword identifier"
                ));
            }
            // Ensure TDZ entry exists even when `check_stmt` is called directly (e.g. `for (let x = ...; ...)`!)
            if let Some(existing) = scopes.last().unwrap().get(name) {
                if existing.initialized {
                    return Err(format!(
                        "Cannot redeclare block-scoped variable '{name}' in the same scope"
                    ));
                }
            } else {
                scopes.last_mut().unwrap().insert(
                    name.clone(),
                    BindingInfo {
                        ty: JsType::Void,
                        mutable: *mutable,
                        initialized: false,
                    },
                );
            }
            if let Some(decl_t) = ty {
                validate_type_well_formed(decl_t, false)?;
            }
            let canon_decl_opt = ty.as_ref().map(|t| canonicalize_record_type(t, aliases));
            let init_ty = check_expr(init, canon_decl_opt.as_ref(), scopes, fn_env, aliases)?;
            if init_ty == JsType::Void {
                return Err(format!(
                    "Variable '{name}' cannot be initialized with a 'void' expression"
                ));
            }
            let final_ty = if let Some(canon_decl) = canon_decl_opt {
                if !types_compatible(&canon_decl, &init_ty) {
                    return Err(format!(
                        "Type mismatch in declaration of '{name}': expected {canon_decl:?}, found {init_ty:?}"
                    ));
                }
                canon_decl
            } else {
                canonicalize_record_type(&init_ty, aliases)
            };
            scopes.last_mut().unwrap().insert(
                name.clone(),
                BindingInfo {
                    ty: final_ty,
                    mutable: *mutable,
                    initialized: true,
                },
            );
            Ok(())
        }
        JsStmt::Assign { name, value } => {
            let b = lookup_var(name, scopes)?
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
                JsType::Record { .. } => {
                    let call_expr = JsExpr::Call {
                        callee: Box::new(JsExpr::Member {
                            object: Box::new(array.clone()),
                            field: "push".to_string(),
                        }),
                        args: vec![value.clone()],
                    };
                    let _ = check_expr(&call_expr, None, scopes, fn_env, aliases)?;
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
            let r_then = check_stmts(
                then_branch,
                scopes,
                fn_env,
                aliases,
                expected_ret,
                loop_depth,
            );
            scopes.pop();
            r_then?;
            scopes.push(HashMap::new());
            let r_else = check_stmts(
                else_branch,
                scopes,
                fn_env,
                aliases,
                expected_ret,
                loop_depth,
            );
            scopes.pop();
            r_else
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
            let res = (|| -> Result<(), String> {
                if let Some(init_s) = init {
                    check_stmt(init_s, scopes, fn_env, aliases, expected_ret, loop_depth)?;
                }
                let cty = check_expr(cond, None, scopes, fn_env, aliases)?;
                if cty != JsType::Boolean {
                    return Err(format!("'for' condition must be boolean, found {cty:?}"));
                }
                if let Some(step_s) = step {
                    check_stmt(step_s, scopes, fn_env, aliases, expected_ret, loop_depth)?;
                }
                check_stmts(body, scopes, fn_env, aliases, expected_ret, loop_depth + 1)
            })();
            scopes.pop();
            res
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
            if let Some(b) = lookup_var(name, scopes)? {
                Ok(b.ty.clone())
            } else if let Some(fty) = fn_env.get(name) {
                Ok(fty.clone())
            } else if matches!(name.as_str(), "NaN" | "Infinity") {
                Ok(JsType::Number)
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
            let (lty, rty) = if matches!(op, JsBinOp::StrictEq | JsBinOp::StrictNe) {
                let lhs_needs_hint = (expr_needs_peer_hint(lhs) && !expr_needs_peer_hint(rhs))
                    || (expr_has_untyped_empty_array(lhs) && !expr_has_untyped_empty_array(rhs));
                if lhs_needs_hint {
                    let rt = check_expr(rhs, None, scopes, fn_env, aliases)?;
                    let lt = check_expr(lhs, Some(&rt), scopes, fn_env, aliases)?;
                    (lt, rt)
                } else {
                    let saved_scopes = scopes.clone();
                    if let Ok(lt) = check_expr(lhs, None, scopes, fn_env, aliases) {
                        if let Ok(rt) = check_expr(rhs, Some(&lt), scopes, fn_env, aliases) {
                            if types_compatible(&lt, &rt) {
                                (lt, rt)
                            } else {
                                *scopes = saved_scopes;
                                let rt2 = check_expr(rhs, None, scopes, fn_env, aliases)?;
                                let lt2 = check_expr(lhs, Some(&rt2), scopes, fn_env, aliases)?;
                                (lt2, rt2)
                            }
                        } else {
                            *scopes = saved_scopes;
                            let rt2 = check_expr(rhs, None, scopes, fn_env, aliases)?;
                            let lt2 = check_expr(lhs, Some(&rt2), scopes, fn_env, aliases)?;
                            (lt2, rt2)
                        }
                    } else {
                        *scopes = saved_scopes;
                        let rt = check_expr(rhs, None, scopes, fn_env, aliases)?;
                        let lt = check_expr(lhs, Some(&rt), scopes, fn_env, aliases)?;
                        (lt, rt)
                    }
                }
            } else {
                let lt = check_expr(lhs, None, scopes, fn_env, aliases)?;
                let rt = check_expr(rhs, None, scopes, fn_env, aliases)?;
                (lt, rt)
            };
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
            let (tty, ety) = if let Some(h) = hint {
                let t = check_expr(then_e, Some(h), scopes, fn_env, aliases)?;
                let e = check_expr(else_e, Some(h), scopes, fn_env, aliases)?;
                (t, e)
            } else {
                let then_needs_peer = (expr_needs_peer_hint(then_e)
                    && !expr_needs_peer_hint(else_e))
                    || (expr_has_untyped_empty_array(then_e)
                        && !expr_has_untyped_empty_array(else_e));
                if then_needs_peer {
                    let e = check_expr(else_e, None, scopes, fn_env, aliases)?;
                    let t = check_expr(then_e, Some(&e), scopes, fn_env, aliases)?;
                    (t, e)
                } else if let Ok(t) = check_expr(then_e, None, scopes, fn_env, aliases) {
                    let e = check_expr(else_e, Some(&t), scopes, fn_env, aliases)?;
                    (t, e)
                } else {
                    let e = check_expr(else_e, None, scopes, fn_env, aliases)?;
                    let t = check_expr(then_e, Some(&e), scopes, fn_env, aliases)?;
                    (t, e)
                }
            };
            if tty == JsType::Void || ety == JsType::Void {
                return Err(
                    "Ternary branches cannot have type 'void' (use 'if / else' statements)"
                        .to_string(),
                );
            }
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
                    return Ok(JsType::Array(Box::new(canonicalize_record_type(
                        elem_ty, aliases,
                    ))));
                }
                return Err(
                    "Empty array literal '[]' requires an explicit Array<T> type annotation"
                        .to_string(),
                );
            }
            let elem_hint = match hint {
                Some(JsType::Array(t)) => Some(t.as_ref()),
                _ => None,
            };
            let seed_idx = if elem_hint.is_some() {
                0
            } else {
                elems
                    .iter()
                    .position(|el| !expr_needs_peer_hint(el))
                    .or_else(|| {
                        elems
                            .iter()
                            .position(|el| !expr_has_untyped_empty_array(el))
                    })
                    .unwrap_or(0)
            };
            let first_ty = check_expr(&elems[seed_idx], elem_hint, scopes, fn_env, aliases)?;
            if first_ty == JsType::Void {
                return Err("Array elements cannot have type 'void'".to_string());
            }
            validate_type_well_formed(&first_ty, false)?;
            for (idx, el) in elems.iter().enumerate() {
                if idx == seed_idx {
                    continue;
                }
                let ety = check_expr(el, elem_hint.or(Some(&first_ty)), scopes, fn_env, aliases)?;
                if !types_compatible(&first_ty, &ety) {
                    return Err(format!(
                        "Heterogeneous array literal: {first_ty:?} vs {ety:?}"
                    ));
                }
            }
            Ok(JsType::Array(Box::new(first_ty)))
        }
        JsExpr::RecordLit(fields) => {
            let canon_hint = hint.map(|h| canonicalize_record_type(h, aliases));
            let mut typed_fields = Vec::new();
            let mut seen = std::collections::HashSet::new();
            for (fname, fexpr) in fields {
                if is_forbidden_record_field_name(fname) {
                    return Err(format!(
                        "Record literal field '{fname}' is reserved or forbidden (ECMA-262 '__proto__' / '__*')"
                    ));
                }
                if !seen.insert(fname.clone()) {
                    return Err(format!("Duplicate field '{fname}' in record literal"));
                }
                let f_hint = match &canon_hint {
                    Some(JsType::Record {
                        fields: h_fields, ..
                    }) => h_fields
                        .iter()
                        .find(|(hk, _)| hk == fname)
                        .map(|(_, ht)| ht),
                    _ => None,
                };
                let fty = check_expr(fexpr, f_hint, scopes, fn_env, aliases)?;
                if fty == JsType::Void {
                    return Err(format!("Record field '{fname}' cannot have type 'void'"));
                }
                typed_fields.push((fname.clone(), fty));
            }
            let anon = JsType::Record {
                name: None,
                fields: typed_fields,
            };
            if let Some(h @ JsType::Record { name: Some(_), .. }) = &canon_hint {
                if types_compatible(h, &anon) {
                    return Ok(h.clone());
                }
            }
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
            if params.len() > 16 {
                return Err(format!(
                    "Arrow function has {} parameters, exceeding verified 16-parameter target limit (.NET System.Func/Action maximum)",
                    params.len()
                ));
            }
            scopes.push(HashMap::new());
            let mut canon_params = Vec::new();
            for (pname, pty) in params {
                if is_reserved_compiler_fn_or_var(pname) {
                    scopes.pop();
                    return Err(format!(
                        "Arrow parameter '{pname}' uses a reserved or keyword identifier"
                    ));
                }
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
                if let Err(msg) = validate_type_well_formed(pty, false) {
                    scopes.pop();
                    return Err(msg);
                }
                let cp = canonicalize_record_type(pty, aliases);
                scopes.last_mut().unwrap().insert(
                    pname.clone(),
                    BindingInfo {
                        ty: cp.clone(),
                        mutable: true,
                        initialized: true,
                    },
                );
                canon_params.push(cp);
            }
            if let Err(msg) = validate_type_well_formed(ret_ty, true) {
                scopes.pop();
                return Err(msg);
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
