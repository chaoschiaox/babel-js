//! Freestanding C++20 source emitter (`emit_cpp_program`) and `clang++` native binary builder.
//!
//! Eliminates C++ Undefined Behavior structurally:
//! - `js_to_uint32` / `js_to_int32` use `std::isfinite`, `std::trunc`, and `std::fmod` (zero `[conv.fpint]` UB);
//! - `js_shl`, `js_shr_s`, `js_shr_u` mask shift counts with `& 31u` (zero `[expr.shift]` UB);
//! - `js_arr_get` / `js_arr_set` perform exact integer and bounds checks, exiting with `101` (`Panicked`) on OOB;
//! - Every identifier is validated against `PathIdOriginTable` (`ids.rt` hygiene).

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ir::{BinOp, ExecSnapshot, MirExpr, MirFunction, MirProgram, MirStmt, MirType, UnOp};
use crate::verify::PathIdOriginTable;

/// Locate a C++20-capable compiler (`Homebrew clang++ 23+`, `Apple clang++`, or `g++`).
pub fn find_cpp_compiler() -> Option<(PathBuf, String)> {
    for cand in [
        "/opt/homebrew/opt/llvm/bin/clang++",
        "/usr/bin/clang++",
        "clang++",
        "g++",
    ] {
        if let Ok(out) = Command::new(cand).arg("--version").output() {
            if out.status.success() {
                let first_line = String::from_utf8_lossy(&out.stdout)
                    .lines()
                    .next()
                    .unwrap_or("clang++")
                    .to_string();
                return Some((PathBuf::from(cand), first_line));
            }
        }
    }
    None
}

/// Emit freestanding, `-Wall -Wextra -Werror`-clean C++20 source for `prog`.
pub fn emit_cpp_program(prog: &MirProgram) -> Result<String, String> {
    let mut id_table = PathIdOriginTable::new();
    for r in &prog.records {
        id_table.register(&format!("rec::{}", r.name), None)?;
    }
    for f in &prog.functions {
        id_table.register(&format!("fn::{}", f.name), None)?;
    }

    let mut out = String::with_capacity(8192);
    out.push_str(CPP_RUNTIME_PRELUDE);

    // 1. Forward-declare all record structs so mutually/nested `std::shared_ptr<Rec_*>` fields compile
    for rec in &prog.records {
        let _ = writeln!(out, "struct Rec_{};", sanitize_ident(&rec.name));
    }
    out.push('\n');

    // 2. Define record structs with constructors
    for rec in &prog.records {
        let rname = format!("Rec_{}", sanitize_ident(&rec.name));
        let _ = writeln!(out, "struct {rname} {{");
        for (fname, fty) in &rec.fields {
            let _ = writeln!(out, "    {} f_{};", cpp_type(fty), sanitize_ident(fname));
        }
        if !rec.fields.is_empty() {
            let ctor_params: Vec<String> = rec
                .fields
                .iter()
                .map(|(fnm, fty)| format!("{} p_{}", cpp_type(fty), sanitize_ident(fnm)))
                .collect();
            let inits: Vec<String> = rec
                .fields
                .iter()
                .map(|(fnm, _)| {
                    let s = sanitize_ident(fnm);
                    format!("f_{s}(std::move(p_{s}))")
                })
                .collect();
            let _ = writeln!(
                out,
                "    explicit {rname}({}) : {} {{}}",
                ctor_params.join(", "),
                inits.join(", ")
            );
        } else {
            let _ = writeln!(out, "    {rname}() = default;");
        }
        out.push_str("};\n\n");
    }

    // 3. Forward-declare all functions (supports mutual recursion)
    for func in &prog.functions {
        let _ = writeln!(out, "{};", cpp_fn_sig(func));
    }
    out.push('\n');

    // 4. Emit function definitions
    for func in &prog.functions {
        if mir_stmt_has_bad_while_step(&func.body) {
            return Err(format!(
                "StepLambdaControlFlowUnsupported in '{}': Return/Break/Continue forbidden inside MirStmt::While.step",
                func.name
            ));
        }
        let _ = writeln!(out, "{} {{", cpp_fn_sig(func));
        emit_cpp_stmt(&func.body, &mut out, 4);
        match func.ret_ty {
            MirType::Num => out.push_str("    return 0.0;\n"),
            MirType::Bool => out.push_str("    return false;\n"),
            MirType::Str => out.push_str("    return std::string();\n"),
            MirType::Unit => {}
            _ => out.push_str("    return {};\n"),
        }
        out.push_str("}\n\n");
    }

    // 5. Entry `int main()`
    out.push_str(
        "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n",
    );

    Ok(out)
}

/// Check whether a `MirStmt::While.step` contains `Return` (any depth) or outer `Break`/`Continue`.
pub(crate) fn mir_step_has_forbidden_ctrl(stmt: &MirStmt, inside_inner_loop: bool) -> bool {
    match stmt {
        MirStmt::Return(_) => true,
        MirStmt::Break | MirStmt::Continue => !inside_inner_loop,
        MirStmt::Seq(a, b) => {
            mir_step_has_forbidden_ctrl(a, inside_inner_loop)
                || mir_step_has_forbidden_ctrl(b, inside_inner_loop)
        }
        MirStmt::If { then_s, else_s, .. } => {
            mir_step_has_forbidden_ctrl(then_s, inside_inner_loop)
                || mir_step_has_forbidden_ctrl(else_s, inside_inner_loop)
        }
        MirStmt::While { step, body, .. } => {
            step.as_deref()
                .is_some_and(|st| mir_step_has_forbidden_ctrl(st, false))
                || mir_step_has_forbidden_ctrl(body, true)
        }
        _ => false,
    }
}

/// Check whether any `MirStmt::While` in `stmt` has forbidden control flow in its `step` clause.
pub(crate) fn mir_stmt_has_bad_while_step(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Seq(a, b) => mir_stmt_has_bad_while_step(a) || mir_stmt_has_bad_while_step(b),
        MirStmt::If { then_s, else_s, .. } => {
            mir_stmt_has_bad_while_step(then_s) || mir_stmt_has_bad_while_step(else_s)
        }
        MirStmt::While { step, body, .. } => {
            step.as_deref()
                .is_some_and(|st| mir_step_has_forbidden_ctrl(st, false))
                || step.as_deref().is_some_and(mir_stmt_has_bad_while_step)
                || mir_stmt_has_bad_while_step(body)
        }
        _ => false,
    }
}

/// Compile an already-written C++20 file (preserving any `@babel-js-roundtrip-v1` footer) and execute it.
pub fn compile_and_run_existing_cpp(
    compiler: &Path,
    cpp_path: &Path,
    bin_path: &Path,
    stem: &str,
) -> Result<ExecSnapshot, String> {
    let build = Command::new(compiler)
        .args([
            "-std=c++20",
            "-O2",
            "-ffp-contract=off",
            "-fno-finite-loops",
            "-Wall",
            "-Wextra",
            "-Wno-infinite-recursion",
            "-Werror",
        ])
        .arg(cpp_path)
        .arg("-o")
        .arg(bin_path)
        .output()
        .map_err(|e| format!("Failed to invoke C++ compiler: {e}"))?;

    if !build.status.success() {
        return Err(format!(
            "C++20 compilation failed for '{stem}':\n{}",
            String::from_utf8_lossy(&build.stderr)
        ));
    }

    let mut run_cmd = Command::new(bin_path);
    crate::backend::run_command_with_timeout(&mut run_cmd, std::time::Duration::from_secs(5))
}

/// Emit C++20 source, compile with `clang++ -std=c++20 -O2 -Wall -Wextra -Werror`, and execute the native binary.
pub fn compile_and_run_cpp(
    compiler: &Path,
    prog: &MirProgram,
    out_dir: &Path,
    stem: &str,
) -> Result<(PathBuf, ExecSnapshot), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let cpp_path = out_dir.join(format!("{stem}.cpp"));
    let bin_path = out_dir.join(format!("{stem}_cpp_bin"));
    let src = emit_cpp_program(prog)?;
    fs::write(&cpp_path, src).map_err(|e| format!("write cpp failed: {e}"))?;
    let snap = compile_and_run_existing_cpp(compiler, &cpp_path, &bin_path, stem)?;
    Ok((bin_path, snap))
}

fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 4);
    let mut prev_underscore = true; // Prefix (`v_`, `fn_`, `f_`, `Rec_`) ends with `_`
    for b in raw.bytes() {
        match b {
            b'Z' => {
                out.push_str("ZZ");
                prev_underscore = false;
            }
            b'_' => {
                if prev_underscore {
                    out.push_str("Z5f");
                    prev_underscore = false;
                } else {
                    out.push('_');
                    prev_underscore = true;
                }
            }
            b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Y' => {
                out.push(b as char);
                prev_underscore = false;
            }
            other => {
                let _ = write!(out, "Z{other:02x}");
                prev_underscore = false;
            }
        }
    }
    out
}

fn needs_ascii_escape_in_emitted_str(ch: char) -> bool {
    let u = ch as u32;
    u < 0x20
        || (0x7F..=0x9F).contains(&u)
        || babel_js_roundtrip_verify::invisible::is_trojan_bidi_or_invisible_format(ch)
        || babel_js_roundtrip_verify::invisible::is_private_use_codepoint(ch)
        || (0xE0000..=0xE007F).contains(&u)
}

fn emit_cpp_str_lit(s: &str) -> String {
    let mut lit = String::with_capacity(s.len() + 2);
    lit.push('"');
    let mut prev_was_qmark = false;
    for ch in s.chars() {
        match ch {
            '"' => {
                lit.push_str("\\\"");
                prev_was_qmark = false;
            }
            '\\' => {
                lit.push_str("\\\\");
                prev_was_qmark = false;
            }
            '\n' => {
                lit.push_str("\\n");
                prev_was_qmark = false;
            }
            '\r' => {
                lit.push_str("\\r");
                prev_was_qmark = false;
            }
            '\t' => {
                lit.push_str("\\t");
                prev_was_qmark = false;
            }
            '?' if prev_was_qmark => {
                lit.push_str("\\?");
                prev_was_qmark = true;
            }
            '?' => {
                lit.push('?');
                prev_was_qmark = true;
            }
            c if needs_ascii_escape_in_emitted_str(c) => {
                let mut utf8_buf = [0u8; 4];
                for &b in c.encode_utf8(&mut utf8_buf).as_bytes() {
                    let _ = write!(lit, "\\{b:03o}");
                }
                prev_was_qmark = false;
            }
            c => {
                lit.push(c);
                prev_was_qmark = false;
            }
        }
    }
    lit.push('"');
    if s.as_bytes().contains(&0) {
        format!("std::string({lit}, {})", s.len())
    } else {
        format!("std::string({lit})")
    }
}

fn cpp_type(ty: &MirType) -> String {
    match ty {
        MirType::Num => "double".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Str => "std::string".to_string(),
        MirType::Unit => "void".to_string(),
        MirType::Array(elem) => format!("std::shared_ptr<std::vector<{}>>", cpp_type(elem)),
        MirType::Record(name) => format!("std::shared_ptr<Rec_{}>", sanitize_ident(name)),
        MirType::Closure { params, ret } => {
            let ps: Vec<String> = params.iter().map(cpp_type).collect();
            format!("std::function<{}({})>", cpp_type(ret), ps.join(", "))
        }
    }
}

fn cpp_fn_sig(func: &MirFunction) -> String {
    let params: Vec<String> = func
        .params
        .iter()
        .map(|(pname, pty)| {
            format!(
                "[[maybe_unused]] {} v_{}",
                cpp_type(pty),
                sanitize_ident(pname)
            )
        })
        .collect();
    format!(
        "{} fn_{}({})",
        cpp_type(&func.ret_ty),
        sanitize_ident(&func.name),
        params.join(", ")
    )
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let bytes = s.as_bytes();
        if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
            return s;
        }
        let mut depth = 0i32;
        let mut in_str = false;
        let mut escaped = false;
        let mut encloses_all = true;
        for (idx, &b) in bytes.iter().enumerate() {
            if in_str {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    in_str = false;
                }
                continue;
            }
            match b {
                b'"' => in_str = true,
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 && idx + 1 < bytes.len() {
                        encloses_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if encloses_all && depth == 0 {
            s = &s[1..s.len() - 1];
        } else {
            return s;
        }
    }
}

fn emit_cpp_stmt(stmt: &MirStmt, out: &mut String, indent: usize) {
    let pad = " ".repeat(indent);
    match stmt {
        MirStmt::Skip => {}
        MirStmt::Let { name, ty, init } => {
            let _ = writeln!(
                out,
                "{pad}[[maybe_unused]] {} v_{} = {};",
                cpp_type(ty),
                sanitize_ident(name),
                emit_cpp_expr(init)
            );
        }
        MirStmt::Assign { name, value } => {
            let san = sanitize_ident(name);
            if matches!(value, MirExpr::Var(rhs) if rhs == name) {
                let _ = writeln!(
                    out,
                    "{pad}v_{san} = static_cast<const decltype(v_{san})&>(v_{san});"
                );
            } else {
                let _ = writeln!(out, "{pad}v_{san} = {};", emit_cpp_expr(value));
            }
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            let _ = writeln!(
                out,
                "{pad}{{ auto a_lhs = {}; auto a_idx = {}; auto a_rhs = {}; js_arr_set(std::move(a_lhs), a_idx, std::move(a_rhs)); }}",
                emit_cpp_expr(array),
                emit_cpp_expr(index),
                emit_cpp_expr(value)
            );
        }
        MirStmt::ArrayPush { array, value } => {
            let _ = writeln!(
                out,
                "{pad}{{ auto a_lhs = {}; auto a_rhs = {}; a_lhs->push_back(std::move(a_rhs)); }}",
                emit_cpp_expr(array),
                emit_cpp_expr(value)
            );
        }
        MirStmt::RecordSet {
            record,
            field,
            value,
            ..
        } => {
            let _ = writeln!(
                out,
                "{pad}{{ auto r_lhs = {}; auto r_rhs = {}; r_lhs->f_{} = std::move(r_rhs); }}",
                emit_cpp_expr(record),
                emit_cpp_expr(value),
                sanitize_ident(field),
            );
        }
        MirStmt::Print { expr, ty } => {
            let formatted = match ty {
                MirType::Num => format!("js_fmt_num({})", emit_cpp_expr(expr)),
                MirType::Bool => format!("(({}) ? \"true\" : \"false\")", emit_cpp_expr(expr)),
                _ => emit_cpp_expr(expr),
            };
            let _ = writeln!(out, "{pad}std::cout << {formatted} << \"\\n\";");
        }
        MirStmt::ExprStmt(e) => {
            let _ = writeln!(out, "{pad}(void)({});", emit_cpp_expr(e));
        }
        MirStmt::Seq(s1, s2) => {
            emit_cpp_stmt(s1, out, indent);
            emit_cpp_stmt(s2, out, indent);
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let cond_s = emit_cpp_expr(cond);
            let _ = writeln!(out, "{pad}if ({}) {{", strip_outer_parens(&cond_s));
            emit_cpp_stmt(then_s, out, indent + 4);
            if *else_s.as_ref() == MirStmt::Skip {
                let _ = writeln!(out, "{pad}}}");
            } else {
                let _ = writeln!(out, "{pad}}} else {{");
                emit_cpp_stmt(else_s, out, indent + 4);
                let _ = writeln!(out, "{pad}}}");
            }
        }
        MirStmt::While { cond, step, body } => {
            let step_clause = match step.as_deref() {
                None => String::new(),
                Some(MirStmt::Assign { name, value }) => {
                    let san = sanitize_ident(name);
                    if matches!(value, MirExpr::Var(rhs) if rhs == name) {
                        format!("v_{san} = static_cast<const decltype(v_{san})&>(v_{san})")
                    } else {
                        format!("v_{san} = {}", emit_cpp_expr(value))
                    }
                }
                Some(MirStmt::RecordSet {
                    record,
                    field,
                    value,
                    ..
                }) => format!(
                    "[&]() {{ auto r_lhs = {}; auto r_rhs = {}; r_lhs->f_{} = std::move(r_rhs); }}()",
                    emit_cpp_expr(record),
                    emit_cpp_expr(value),
                    sanitize_ident(field),
                ),
                Some(MirStmt::ArraySet {
                    array,
                    index,
                    value,
                }) => format!(
                    "[&]() {{ auto a_lhs = {}; auto a_idx = {}; auto a_rhs = {}; js_arr_set(std::move(a_lhs), a_idx, std::move(a_rhs)); }}()",
                    emit_cpp_expr(array),
                    emit_cpp_expr(index),
                    emit_cpp_expr(value),
                ),
                Some(MirStmt::ArrayPush { array, value }) => format!(
                    "[&]() {{ auto a_lhs = {}; auto a_rhs = {}; a_lhs->push_back(std::move(a_rhs)); }}()",
                    emit_cpp_expr(array),
                    emit_cpp_expr(value),
                ),
                Some(other) => {
                    let mut inner = String::new();
                    emit_cpp_stmt(other, &mut inner, 0);
                    format!("[&]() {{ {} }}()", inner.trim())
                }
            };
            let cond_s = emit_cpp_expr(cond);
            let _ = writeln!(
                out,
                "{pad}for (; {}; {step_clause}) {{",
                strip_outer_parens(&cond_s)
            );
            emit_cpp_stmt(body, out, indent + 4);
            let _ = writeln!(out, "{pad}}}");
        }
        MirStmt::Break => {
            let _ = writeln!(out, "{pad}break;");
        }
        MirStmt::Continue => {
            let _ = writeln!(out, "{pad}continue;");
        }
        MirStmt::Return(MirExpr::UnitLit) => {
            let _ = writeln!(out, "{pad}return;");
        }
        MirStmt::Return(e) => {
            let _ = writeln!(out, "{pad}return {};", emit_cpp_expr(e));
        }
    }
}

fn expr_may_effect_or_trap(expr: &MirExpr) -> bool {
    match expr {
        MirExpr::Call { .. } | MirExpr::CallClosure { .. } | MirExpr::ArrayGet { .. } => true,
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => false,
        MirExpr::Unary { expr: inner, .. }
        | MirExpr::ArrayLen { array: inner }
        | MirExpr::StrLen { str_expr: inner }
        | MirExpr::RecordGet { record: inner, .. } => expr_may_effect_or_trap(inner),
        MirExpr::Binary { lhs, rhs, .. } => {
            expr_may_effect_or_trap(lhs) || expr_may_effect_or_trap(rhs)
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            expr_may_effect_or_trap(cond)
                || expr_may_effect_or_trap(then_e)
                || expr_may_effect_or_trap(else_e)
        }
        MirExpr::MakeClosure { captures, .. } => {
            captures.iter().any(|(_, ce)| expr_may_effect_or_trap(ce))
        }
        MirExpr::AllocArray { elems, .. } => elems.iter().any(expr_may_effect_or_trap),
        MirExpr::AllocRecord { fields, .. } => {
            fields.iter().any(|(_, fe)| expr_may_effect_or_trap(fe))
        }
    }
}

fn emit_cpp_binop_str(op: BinOp, l: &str, r: &str) -> String {
    match op {
        BinOp::Add => format!("(({l}) + ({r}))"),
        BinOp::StrConcat => format!("js_str_concat({l}, {r})"),
        BinOp::Sub => format!("(({l}) - ({r}))"),
        BinOp::Mul => format!("(({l}) * ({r}))"),
        BinOp::Div => format!("(({l}) / ({r}))"),
        BinOp::Rem => format!("std::fmod({l}, {r})"),
        BinOp::Eq => format!("(({l}) == ({r}))"),
        BinOp::Ne => format!("(({l}) != ({r}))"),
        BinOp::Lt => format!("(({l}) < ({r}))"),
        BinOp::Le => format!("(({l}) <= ({r}))"),
        BinOp::Gt => format!("(({l}) > ({r}))"),
        BinOp::Ge => format!("(({l}) >= ({r}))"),
        BinOp::And => format!("(({l}) && ({r}))"),
        BinOp::Or => format!("(({l}) || ({r}))"),
        BinOp::BitAnd => format!("js_bit_and({l}, {r})"),
        BinOp::BitOr => format!("js_bit_or({l}, {r})"),
        BinOp::BitXor => format!("js_bit_xor({l}, {r})"),
        BinOp::Shl => format!("js_shl({l}, {r})"),
        BinOp::ShrSigned => format!("js_shr_s({l}, {r})"),
        BinOp::ShrUnsigned => format!("js_shr_u({l}, {r})"),
    }
}

fn emit_cpp_expr(expr: &MirExpr) -> String {
    emit_cpp_expr_at(expr, 0)
}

fn emit_cpp_expr_at(expr: &MirExpr, seq_depth: usize) -> String {
    match expr {
        MirExpr::NumLit(n) => {
            if n.is_nan() {
                "std::numeric_limits<double>::quiet_NaN()".to_string()
            } else if n.is_infinite() {
                if n.is_sign_positive() {
                    "std::numeric_limits<double>::infinity()".to_string()
                } else {
                    "(-std::numeric_limits<double>::infinity())".to_string()
                }
            } else if *n == 0.0 && n.is_sign_negative() {
                "(-0.0)".to_string()
            } else {
                format!("({n:?})")
            }
        }
        MirExpr::BoolLit(b) => b.to_string(),
        MirExpr::StrLit(s) => emit_cpp_str_lit(s),
        MirExpr::UnitLit => "void()".to_string(),
        MirExpr::Var(name) => format!("v_{}", sanitize_ident(name)),
        MirExpr::Unary { op, expr: inner } => {
            let ie = emit_cpp_expr_at(inner, seq_depth);
            match op {
                UnOp::Neg => format!("(-({ie}))"),
                UnOp::Not => format!("(!({ie}))"),
                UnOp::BitNot => format!("js_bit_not({ie})"),
            }
        }
        MirExpr::Binary { op, lhs, rhs } => {
            if !matches!(op, BinOp::And | BinOp::Or)
                && (expr_may_effect_or_trap(lhs) || expr_may_effect_or_trap(rhs))
            {
                let l = emit_cpp_expr_at(lhs, seq_depth + 1);
                let r = emit_cpp_expr_at(rhs, seq_depth + 1);
                let t0 = format!("s_{seq_depth}_0");
                let t1 = format!("s_{seq_depth}_1");
                let core = emit_cpp_binop_str(*op, &t0, &t1);
                format!("[&]() {{ auto {t0} = {l}; auto {t1} = {r}; return {core}; }}()")
            } else {
                let l = emit_cpp_expr_at(lhs, seq_depth);
                let r_raw = emit_cpp_expr_at(rhs, seq_depth);
                let r = if matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                ) && l == r_raw
                    && matches!(lhs.as_ref(), MirExpr::Var(_) | MirExpr::RecordGet { .. })
                {
                    format!("static_cast<const decltype({l})&>({l})")
                } else {
                    r_raw
                };
                emit_cpp_binop_str(*op, &l, &r)
            }
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => format!(
            "(({}) ? ({}) : ({}))",
            emit_cpp_expr_at(cond, seq_depth),
            emit_cpp_expr_at(then_e, seq_depth),
            emit_cpp_expr_at(else_e, seq_depth)
        ),
        MirExpr::Call { callee, args } => {
            if args.len() >= 2 && args.iter().any(expr_may_effect_or_trap) {
                let mut binds = Vec::with_capacity(args.len());
                let mut tnames = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let tn = format!("s_{seq_depth}_{i}");
                    binds.push(format!(
                        "auto {tn} = {};",
                        emit_cpp_expr_at(a, seq_depth + 1)
                    ));
                    tnames.push(tn);
                }
                format!(
                    "[&]() {{ {} return fn_{}({}); }}()",
                    binds.join(" "),
                    sanitize_ident(callee),
                    tnames.join(", ")
                )
            } else {
                let a: Vec<String> = args
                    .iter()
                    .map(|x| emit_cpp_expr_at(x, seq_depth))
                    .collect();
                format!("fn_{}({})", sanitize_ident(callee), a.join(", "))
            }
        }
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => {
            let cap_vals: Vec<String> = captures
                .iter()
                .map(|(_, e)| emit_cpp_expr_at(e, seq_depth))
                .collect();
            let env_ctor = format!(
                "std::shared_ptr<Rec_{}>(new Rec_{}{{{}}})",
                sanitize_ident(env_record),
                sanitize_ident(env_record),
                cap_vals.join(", ")
            );
            let lam_params: Vec<String> = param_types
                .iter()
                .enumerate()
                .map(|(i, t)| format!("{} a_{i}", cpp_type(t)))
                .collect();
            let mut call_args = vec!["cap_env".to_string()];
            for i in 0..param_types.len() {
                call_args.push(format!("a_{i}"));
            }
            let fn_sym = format!("fn_{}", sanitize_ident(func_name));
            let body = if *ret_type == MirType::Unit {
                format!("{fn_sym}({});", call_args.join(", "))
            } else {
                format!("return {fn_sym}({});", call_args.join(", "))
            };
            format!(
                "{}([cap_env = {env_ctor}]({}) -> {} {{ {body} }})",
                cpp_type(&MirType::Closure {
                    params: param_types.clone(),
                    ret: Box::new(ret_type.clone()),
                }),
                lam_params.join(", "),
                cpp_type(ret_type)
            )
        }
        MirExpr::CallClosure { closure, args, .. } => {
            if !args.is_empty()
                && (expr_may_effect_or_trap(closure) || args.iter().any(expr_may_effect_or_trap))
            {
                let mut binds = Vec::with_capacity(args.len() + 1);
                let clo_t = format!("s_{seq_depth}_0");
                binds.push(format!(
                    "auto {clo_t} = {};",
                    emit_cpp_expr_at(closure, seq_depth + 1)
                ));
                let mut tnames = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let tn = format!("s_{seq_depth}_{}", i + 1);
                    binds.push(format!(
                        "auto {tn} = {};",
                        emit_cpp_expr_at(a, seq_depth + 1)
                    ));
                    tnames.push(tn);
                }
                format!(
                    "[&]() {{ {} return ({clo_t})({}); }}()",
                    binds.join(" "),
                    tnames.join(", ")
                )
            } else {
                let a: Vec<String> = args
                    .iter()
                    .map(|x| emit_cpp_expr_at(x, seq_depth))
                    .collect();
                format!(
                    "({})({})",
                    emit_cpp_expr_at(closure, seq_depth),
                    a.join(", ")
                )
            }
        }
        MirExpr::AllocArray { elem_ty, elems } => {
            let vals: Vec<String> = elems
                .iter()
                .map(|x| emit_cpp_expr_at(x, seq_depth))
                .collect();
            format!(
                "std::make_shared<std::vector<{}>>(std::initializer_list<{}>{{{}}})",
                cpp_type(elem_ty),
                cpp_type(elem_ty),
                vals.join(", ")
            )
        }
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => {
            if expr_may_effect_or_trap(array) || expr_may_effect_or_trap(index) {
                let t0 = format!("s_{seq_depth}_0");
                let t1 = format!("s_{seq_depth}_1");
                format!(
                    "[&]() {{ auto {t0} = {}; auto {t1} = {}; return js_arr_get<{}>({t0}, {t1}); }}()",
                    emit_cpp_expr_at(array, seq_depth + 1),
                    emit_cpp_expr_at(index, seq_depth + 1),
                    cpp_type(elem_ty)
                )
            } else {
                format!(
                    "js_arr_get<{}>({}, {})",
                    cpp_type(elem_ty),
                    emit_cpp_expr_at(array, seq_depth),
                    emit_cpp_expr_at(index, seq_depth)
                )
            }
        }
        MirExpr::ArrayLen { array } => {
            format!(
                "static_cast<double>(({})->size())",
                emit_cpp_expr_at(array, seq_depth)
            )
        }
        MirExpr::StrLen { str_expr } => {
            format!(
                "js_str_utf16_len({})",
                emit_cpp_expr_at(str_expr, seq_depth)
            )
        }
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => {
            let fvals: Vec<String> = fields
                .iter()
                .map(|(_, v)| emit_cpp_expr_at(v, seq_depth))
                .collect();
            let sname = sanitize_ident(record_name);
            format!(
                "std::shared_ptr<Rec_{sname}>(new Rec_{sname}{{{}}})",
                fvals.join(", ")
            )
        }
        MirExpr::RecordGet { record, field, .. } => {
            format!(
                "({})->f_{}",
                emit_cpp_expr_at(record, seq_depth),
                sanitize_ident(field)
            )
        }
    }
}

pub(crate) const CPP_RUNTIME_PRELUDE: &str = r#"// Generated by babel-js verified compiler (C++20 target)
#pragma STDC FP_CONTRACT OFF
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

[[maybe_unused]] static inline uint32_t js_to_uint32(double x) {
    if (!std::isfinite(x) || x == 0.0) {
        return 0u;
    }
    double r = std::fmod(std::trunc(x), 4294967296.0);
    if (r < 0.0) {
        r += 4294967296.0;
    }
    return static_cast<uint32_t>(r);
}

[[maybe_unused]] static inline int32_t js_to_int32(double x) {
    return static_cast<int32_t>(js_to_uint32(x));
}

[[maybe_unused]] static inline double js_bit_not(double a) {
    return static_cast<double>(~js_to_int32(a));
}

[[maybe_unused]] static inline double js_bit_and(double a, double b) {
    return static_cast<double>(js_to_int32(a) & js_to_int32(b));
}

[[maybe_unused]] static inline double js_bit_or(double a, double b) {
    return static_cast<double>(js_to_int32(a) | js_to_int32(b));
}

[[maybe_unused]] static inline double js_bit_xor(double a, double b) {
    return static_cast<double>(js_to_int32(a) ^ js_to_int32(b));
}

[[maybe_unused]] static inline double js_shl(double a, double b) {
    uint32_t shift = js_to_uint32(b) & 31u;
    uint32_t res = static_cast<uint32_t>(js_to_int32(a)) << shift;
    return static_cast<double>(static_cast<int32_t>(res));
}

[[maybe_unused]] static inline double js_shr_s(double a, double b) {
    uint32_t shift = js_to_uint32(b) & 31u;
    return static_cast<double>(js_to_int32(a) >> shift);
}

[[maybe_unused]] static inline double js_shr_u(double a, double b) {
    uint32_t shift = js_to_uint32(b) & 31u;
    return static_cast<double>(js_to_uint32(a) >> shift);
}

template <typename T>
static inline T js_arr_get(std::shared_ptr<std::vector<T>> arr, double idx) {
    if (!arr || !std::isfinite(idx) || idx < 0.0 || std::trunc(idx) != idx || idx >= static_cast<double>(arr->size())) {
        std::cerr << "Deterministic trap: array index out of bounds\n";
        std::exit(101);
    }
    size_t i = static_cast<size_t>(idx);
    if (i >= arr->size()) {
        std::cerr << "Deterministic trap: array index out of bounds\n";
        std::exit(101);
    }
    return (*arr)[i];
}

template <typename T>
static inline void js_arr_set(std::shared_ptr<std::vector<T>> arr, double idx, T val) {
    if (!arr || !std::isfinite(idx) || idx < 0.0 || std::trunc(idx) != idx || idx >= static_cast<double>(arr->size())) {
        std::cerr << "Deterministic trap: array index out of bounds\n";
        std::exit(101);
    }
    size_t i = static_cast<size_t>(idx);
    if (i >= arr->size()) {
        std::cerr << "Deterministic trap: array index out of bounds\n";
        std::exit(101);
    }
    (*arr)[i] = std::move(val);
}

[[maybe_unused]] static inline std::string js_str_concat(std::string a, std::string b) {
    return a + b;
}

[[maybe_unused]] static inline double js_str_utf16_len(const std::string& s) {
    size_t units = 0;
    for (size_t i = 0; i < s.size();) {
        unsigned char c = static_cast<unsigned char>(s[i]);
        if (c < 0x80) {
            units += 1;
            i += 1;
        } else if ((c >> 5) == 0x6) {
            units += 1;
            i += 2;
        } else if ((c >> 4) == 0xE) {
            units += 1;
            i += 3;
        } else {
            units += 2;
            i += 4;
        }
    }
    return static_cast<double>(units);
}

[[maybe_unused]] static inline std::string js_fmt_num(double n) {
    if (std::isnan(n)) return "NaN";
    if (std::isinf(n)) return n > 0.0 ? "Infinity" : "-Infinity";
    if (n == 0.0) return "0";
    bool neg = std::signbit(n);
    double abs_n = std::abs(n);
    char buf[64];
    auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), abs_n, std::chars_format::scientific);
    if (ec != std::errc{}) return "NaN";
    std::string sci(buf, ptr);
    auto epos = sci.find('e');
    if (epos == std::string::npos) epos = sci.find('E');
    std::string mant = (epos == std::string::npos) ? sci : sci.substr(0, epos);
    int exp_val = (epos == std::string::npos) ? 0 : std::stoi(sci.substr(epos + 1));
    std::string digits;
    int dec_exp = exp_val;
    auto dpos = mant.find('.');
    if (dpos != std::string::npos) {
        digits = mant.substr(0, dpos) + mant.substr(dpos + 1);
        dec_exp -= static_cast<int>(mant.size() - 1 - dpos);
    } else {
        digits = mant;
    }
    while (digits.size() > 1 && digits.front() == '0') digits.erase(digits.begin());
    while (digits.size() > 1 && digits.back() == '0') {
        digits.pop_back();
        dec_exp += 1;
    }
    int k = static_cast<int>(digits.size());
    int n_pos = dec_exp + k;
    std::string body;
    if (k <= n_pos && n_pos <= 21) {
        body = digits + std::string(static_cast<std::size_t>(n_pos - k), '0');
    } else if (0 < n_pos && n_pos <= 21) {
        body = digits.substr(0, static_cast<std::size_t>(n_pos)) + "." +
               digits.substr(static_cast<std::size_t>(n_pos));
    } else if (-6 < n_pos && n_pos <= 0) {
        body = "0." + std::string(static_cast<std::size_t>(-n_pos), '0') + digits;
    } else {
        int sci_e = n_pos - 1;
        char sign_ch = (sci_e >= 0) ? '+' : '-';
        int abs_e = (sci_e >= 0) ? sci_e : -sci_e;
        if (digits.size() == 1) {
            body = digits + "e" + sign_ch + std::to_string(abs_e);
        } else {
            body = digits.substr(0, 1) + "." + digits.substr(1) + "e" + sign_ch + std::to_string(abs_e);
        }
    }
    return neg ? ("-" + body) : body;
}

"#;
