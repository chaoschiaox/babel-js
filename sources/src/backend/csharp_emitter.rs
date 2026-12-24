//! Self-contained C# 13 / .NET 9 emitter (`emit_csharp_program`) and `dotnet` builder/runner.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ir::{BinOp, ExecSnapshot, MirExpr, MirProgram, MirStmt, MirType, UnOp};
use crate::verify::PathIdOriginTable;

/// Locate `dotnet` CLI on host (`/usr/local/share/dotnet/dotnet`, `/opt/homebrew/bin/dotnet`, or `PATH`).
pub fn find_dotnet() -> Option<(PathBuf, String)> {
    for cand in [
        "/usr/local/share/dotnet/dotnet",
        "/opt/homebrew/bin/dotnet",
        "dotnet",
    ] {
        if let Ok(out) = Command::new(cand).arg("--version").output() {
            if out.status.success() {
                let ver = String::from_utf8_lossy(&out.stdout).trim().to_string();
                return Some((PathBuf::from(cand), ver));
            }
        }
    }
    None
}

/// Emit self-contained C# 13 source code for `prog`.
pub fn emit_csharp_program(prog: &MirProgram) -> Result<String, String> {
    let mut id_table = PathIdOriginTable::new();
    for r in &prog.records {
        id_table.register(&format!("cs_rec::{}", r.name), None)?;
    }
    for f in &prog.functions {
        id_table.register(&format!("cs_fn::{}", f.name), None)?;
    }

    let mut out = String::with_capacity(8192);
    out.push_str(CSHARP_RUNTIME_HEADER);

    // 1. Record / capture classes
    for rec in &prog.records {
        for (_, fty) in &rec.fields {
            validate_cs_mir_type_arity(fty)?;
        }
        let rname = format!("Rec_{}", sanitize_ident(&rec.name));
        let _ = writeln!(out, "public sealed class {rname} {{");
        for (fname, fty) in &rec.fields {
            let _ = writeln!(
                out,
                "    public {} f_{};",
                cs_type(fty),
                sanitize_ident(fname)
            );
        }
        let ctor_params: Vec<String> = rec
            .fields
            .iter()
            .map(|(fnm, fty)| format!("{} p_{}", cs_type(fty), sanitize_ident(fnm)))
            .collect();
        let _ = writeln!(out, "    public {rname}({}) {{", ctor_params.join(", "));
        for (fname, _) in &rec.fields {
            let s = sanitize_ident(fname);
            let _ = writeln!(out, "        this.f_{s} = p_{s};");
        }
        out.push_str("    }\n}\n\n");
    }

    // 2. Program class with static methods and `Main`
    out.push_str("public static class BabelJsProgram {\n");
    for func in &prog.functions {
        if crate::backend::cpp_emitter::mir_stmt_has_bad_while_step(&func.body) {
            return Err(format!(
                "StepLambdaControlFlowUnsupported in '{}': Return/Break/Continue forbidden inside MirStmt::While.step",
                func.name
            ));
        }
        for (_, pty) in &func.params {
            validate_cs_mir_type_arity(pty)?;
        }
        validate_cs_mir_type_arity(&func.ret_ty)?;
        validate_cs_stmt_arity(&func.body)?;
        let params: Vec<String> = func
            .params
            .iter()
            .map(|(pname, pty)| format!("{} v_{}", cs_type(pty), sanitize_ident(pname)))
            .collect();
        let _ = writeln!(
            out,
            "    public static {} fn_{}({}) {{",
            cs_type(&func.ret_ty),
            sanitize_ident(&func.name),
            params.join(", ")
        );
        emit_cs_stmt(&func.body, &mut out, 8, func.ret_ty == MirType::Unit);
        if !super::roundtrip::js_mir_stmt_definitely_returns(&func.body) {
            match func.ret_ty {
                MirType::Num => out.push_str("        return 0.0;\n"),
                MirType::Bool => out.push_str("        return false;\n"),
                MirType::Str => out.push_str("        return \"\";\n"),
                MirType::Unit => {}
                _ => out.push_str("        return default!;\n"),
            }
        }
        out.push_str("    }\n\n");
    }

    out.push_str(
        "    public static int Main() {\n        double ret = fn_main();\n        Console.WriteLine(\"__RETURN__:\" + ((ret == 0.0 && double.IsNegativeInfinity(1.0 / ret)) ? \"-0\" : JsRt.FmtNum(ret)));\n        return 0;\n    }\n}\n",
    );

    Ok(out)
}

/// Write a C# `.csproj` + `Program.cs`, build with `dotnet build -c Release`, and run the compiled `.dll`.
pub fn compile_and_run_csharp(
    dotnet_bin: &Path,
    prog: &MirProgram,
    out_dir: &Path,
    stem: &str,
) -> Result<(PathBuf, ExecSnapshot), String> {
    let proj_dir = out_dir.join(format!("{stem}_cs"));
    fs::create_dir_all(&proj_dir).map_err(|e| format!("mkdir failed: {e}"))?;

    let csproj_path = proj_dir.join(format!("{stem}.csproj"));
    let cs_path = proj_dir.join("Program.cs");

    let csproj = r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net9.0</TargetFramework>
    <ImplicitUsings>disable</ImplicitUsings>
    <Nullable>enable</Nullable>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
    <NoWarn>CS0162;CS0219</NoWarn>
  </PropertyGroup>
</Project>
"#;
    fs::write(&csproj_path, csproj).map_err(|e| format!("write csproj failed: {e}"))?;
    let cs_src = emit_csharp_program(prog)?;
    fs::write(&cs_path, cs_src).map_err(|e| format!("write Program.cs failed: {e}"))?;

    let bin_out = proj_dir.join("bin_out");
    let build = Command::new(dotnet_bin)
        .args(["build", "-c", "Release", "--nologo", "-v", "q", "-o"])
        .arg(&bin_out)
        .arg(&csproj_path)
        .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
        .env("DOTNET_NOLOGO", "1")
        .output()
        .map_err(|e| format!("Failed to invoke dotnet build: {e}"))?;

    if !build.status.success() {
        return Err(format!(
            "C# compilation failed for '{stem}':\n{}\n{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        ));
    }

    let dll_path = bin_out.join(format!("{stem}.dll"));
    let mut run_cmd = Command::new(dotnet_bin);
    run_cmd
        .arg(&dll_path)
        .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1");
    let snap =
        crate::backend::run_command_with_timeout(&mut run_cmd, std::time::Duration::from_secs(5))?;
    Ok((dll_path, snap))
}

fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 4);
    let mut prev_underscore = true;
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

fn emit_cs_str_lit(s: &str) -> String {
    let mut lit = String::with_capacity(s.len() + 2);
    lit.push('"');
    for ch in s.chars() {
        match ch {
            '"' => lit.push_str("\\\""),
            '\\' => lit.push_str("\\\\"),
            '\n' => lit.push_str("\\n"),
            '\r' => lit.push_str("\\r"),
            '\t' => lit.push_str("\\t"),
            c if needs_ascii_escape_in_emitted_str(c) => {
                let cp = c as u32;
                if cp <= 0xFFFF {
                    let _ = write!(lit, "\\u{cp:04x}");
                } else {
                    let _ = write!(lit, "\\U{cp:08X}");
                }
            }
            c => lit.push(c),
        }
    }
    lit.push('"');
    lit
}

fn validate_cs_mir_type_arity(ty: &MirType) -> Result<(), String> {
    match ty {
        MirType::Array(elem) => validate_cs_mir_type_arity(elem),
        MirType::Closure { params, ret } => {
            if params.len() > 16 {
                return Err(format!(
                    "CsharpClosureArityExceeds16: {} parameters exceeds .NET Action/Func 16-parameter limit",
                    params.len()
                ));
            }
            for p in params {
                validate_cs_mir_type_arity(p)?;
            }
            validate_cs_mir_type_arity(ret)
        }
        _ => Ok(()),
    }
}

fn validate_cs_expr_arity(expr: &MirExpr) -> Result<(), String> {
    match expr {
        MirExpr::Unary { expr: inner, .. }
        | MirExpr::ArrayLen { array: inner }
        | MirExpr::StrLen { str_expr: inner }
        | MirExpr::RecordGet { record: inner, .. } => validate_cs_expr_arity(inner),
        MirExpr::Binary { lhs, rhs, .. } => {
            validate_cs_expr_arity(lhs)?;
            validate_cs_expr_arity(rhs)
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            validate_cs_expr_arity(cond)?;
            validate_cs_expr_arity(then_e)?;
            validate_cs_expr_arity(else_e)
        }
        MirExpr::Call { args, .. } => args.iter().try_for_each(validate_cs_expr_arity),
        MirExpr::MakeClosure {
            captures,
            param_types,
            ret_type,
            ..
        } => {
            if param_types.len() > 16 {
                return Err(format!(
                    "CsharpClosureArityExceeds16: {} parameters exceeds .NET Action/Func 16-parameter limit",
                    param_types.len()
                ));
            }
            for pt in param_types {
                validate_cs_mir_type_arity(pt)?;
            }
            validate_cs_mir_type_arity(ret_type)?;
            captures
                .iter()
                .try_for_each(|(_, ce)| validate_cs_expr_arity(ce))
        }
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => {
            validate_cs_mir_type_arity(ret_type)?;
            validate_cs_expr_arity(closure)?;
            args.iter().try_for_each(validate_cs_expr_arity)
        }
        MirExpr::AllocArray { elem_ty, elems } => {
            validate_cs_mir_type_arity(elem_ty)?;
            elems.iter().try_for_each(validate_cs_expr_arity)
        }
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => {
            validate_cs_mir_type_arity(elem_ty)?;
            validate_cs_expr_arity(array)?;
            validate_cs_expr_arity(index)
        }
        MirExpr::AllocRecord { fields, .. } => fields
            .iter()
            .try_for_each(|(_, fe)| validate_cs_expr_arity(fe)),
        _ => Ok(()),
    }
}

fn validate_cs_stmt_arity(stmt: &MirStmt) -> Result<(), String> {
    match stmt {
        MirStmt::Let { ty, init, .. } => {
            validate_cs_mir_type_arity(ty)?;
            validate_cs_expr_arity(init)
        }
        MirStmt::Assign { value, .. } => validate_cs_expr_arity(value),
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            validate_cs_expr_arity(array)?;
            validate_cs_expr_arity(index)?;
            validate_cs_expr_arity(value)
        }
        MirStmt::ArrayPush { array, value } => {
            validate_cs_expr_arity(array)?;
            validate_cs_expr_arity(value)
        }
        MirStmt::RecordSet { record, value, .. } => {
            validate_cs_expr_arity(record)?;
            validate_cs_expr_arity(value)
        }
        MirStmt::Print { expr, ty } => {
            validate_cs_mir_type_arity(ty)?;
            validate_cs_expr_arity(expr)
        }
        MirStmt::ExprStmt(e) | MirStmt::Return(e) => validate_cs_expr_arity(e),
        MirStmt::Seq(a, b) => {
            validate_cs_stmt_arity(a)?;
            validate_cs_stmt_arity(b)
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            validate_cs_expr_arity(cond)?;
            validate_cs_stmt_arity(then_s)?;
            validate_cs_stmt_arity(else_s)
        }
        MirStmt::While { cond, step, body } => {
            validate_cs_expr_arity(cond)?;
            if let Some(st) = step {
                validate_cs_stmt_arity(st)?;
            }
            validate_cs_stmt_arity(body)
        }
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => Ok(()),
    }
}

fn cs_type(ty: &MirType) -> String {
    match ty {
        MirType::Num => "double".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Str => "string".to_string(),
        MirType::Unit => "void".to_string(),
        MirType::Array(elem) => format!("List<{}>", cs_type(elem)),
        MirType::Record(name) => format!("Rec_{}", sanitize_ident(name)),
        MirType::Closure { params, ret } => {
            let mut ps: Vec<String> = params.iter().map(cs_type).collect();
            if **ret == MirType::Unit {
                if ps.is_empty() {
                    "Action".to_string()
                } else {
                    format!("Action<{}>", ps.join(", "))
                }
            } else {
                ps.push(cs_type(ret));
                format!("Func<{}>", ps.join(", "))
            }
        }
    }
}

fn emit_cs_stmt(stmt: &MirStmt, out: &mut String, indent: usize, fn_is_void: bool) {
    let pad = " ".repeat(indent);
    match stmt {
        MirStmt::Skip => {}
        MirStmt::Let { name, ty, init } => {
            let _ = writeln!(
                out,
                "{pad}{} v_{} = {};",
                cs_type(ty),
                sanitize_ident(name),
                emit_cs_expr(init)
            );
        }
        MirStmt::Assign { name, value } => {
            let san = sanitize_ident(name);
            if matches!(value, MirExpr::Var(rhs) if rhs == name) {
                let _ = writeln!(out, "{pad}v_{san} = JsRt.Id(v_{san});");
            } else {
                let _ = writeln!(out, "{pad}v_{san} = {};", emit_cs_expr(value));
            }
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            let _ = writeln!(
                out,
                "{pad}JsRt.ArrSet({}, {}, {});",
                emit_cs_expr(array),
                emit_cs_expr(index),
                emit_cs_expr(value)
            );
        }
        MirStmt::ArrayPush { array, value } => {
            let _ = writeln!(
                out,
                "{pad}({}).Add({});",
                emit_cs_expr(array),
                emit_cs_expr(value)
            );
        }
        MirStmt::RecordSet {
            record,
            field,
            value,
            ..
        } => {
            let lhs_s = format!("({}).f_{}", emit_cs_expr(record), sanitize_ident(field));
            let rhs_s = emit_cs_expr(value);
            if lhs_s == rhs_s {
                let _ = writeln!(out, "{pad}{lhs_s} = JsRt.Id({rhs_s});");
            } else {
                let _ = writeln!(out, "{pad}{lhs_s} = {rhs_s};");
            }
        }
        MirStmt::Print { expr, ty } => {
            let formatted = match ty {
                MirType::Num => format!("JsRt.FmtNum({})", emit_cs_expr(expr)),
                MirType::Bool => format!("(({}) ? \"true\" : \"false\")", emit_cs_expr(expr)),
                _ => emit_cs_expr(expr),
            };
            let _ = writeln!(out, "{pad}Console.WriteLine({formatted});");
        }
        MirStmt::ExprStmt(e) => match e {
            MirExpr::Call { .. } | MirExpr::CallClosure { .. } => {
                let _ = writeln!(out, "{pad}{};", emit_cs_expr(e));
            }
            _ => {
                let _ = writeln!(out, "{pad}_ = {};", emit_cs_expr(e));
            }
        },
        MirStmt::Seq(s1, s2) => {
            emit_cs_stmt(s1, out, indent, fn_is_void);
            emit_cs_stmt(s2, out, indent, fn_is_void);
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let _ = writeln!(out, "{pad}if ({}) {{", emit_cs_expr(cond));
            emit_cs_stmt(then_s, out, indent + 4, fn_is_void);
            if *else_s.as_ref() == MirStmt::Skip {
                let _ = writeln!(out, "{pad}}}");
            } else {
                let _ = writeln!(out, "{pad}}} else {{");
                emit_cs_stmt(else_s, out, indent + 4, fn_is_void);
                let _ = writeln!(out, "{pad}}}");
            }
        }
        MirStmt::While { cond, step, body } => {
            let step_clause = match step.as_deref() {
                None => String::new(),
                Some(MirStmt::Assign { name, value }) => {
                    let san = sanitize_ident(name);
                    if matches!(value, MirExpr::Var(rhs) if rhs == name) {
                        format!("v_{san} = JsRt.Id(v_{san})")
                    } else {
                        format!("v_{san} = {}", emit_cs_expr(value))
                    }
                }
                Some(MirStmt::RecordSet {
                    record,
                    field,
                    value,
                    ..
                }) => {
                    let lhs_s = format!("({}).f_{}", emit_cs_expr(record), sanitize_ident(field));
                    let rhs_s = emit_cs_expr(value);
                    if lhs_s == rhs_s {
                        format!("{lhs_s} = JsRt.Id({rhs_s})")
                    } else {
                        format!("{lhs_s} = {rhs_s}")
                    }
                }
                Some(other) => {
                    let mut inner = String::new();
                    emit_cs_stmt(other, &mut inner, 0, fn_is_void);
                    format!("((Action)(() => {{ {} }}))()", inner.trim())
                }
            };
            let _ = writeln!(out, "{pad}for (; {}; {step_clause}) {{", emit_cs_expr(cond));
            emit_cs_stmt(body, out, indent + 4, fn_is_void);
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
        MirStmt::Return(e) if fn_is_void => {
            let _ = writeln!(out, "{pad}{{ {}; return; }}", emit_cs_expr(e));
        }
        MirStmt::Return(e) => {
            let _ = writeln!(out, "{pad}return {};", emit_cs_expr(e));
        }
    }
}

fn emit_cs_expr(expr: &MirExpr) -> String {
    match expr {
        MirExpr::NumLit(n) => {
            if n.is_nan() {
                "double.NaN".to_string()
            } else if n.is_infinite() {
                if n.is_sign_positive() {
                    "double.PositiveInfinity".to_string()
                } else {
                    "double.NegativeInfinity".to_string()
                }
            } else if *n == 0.0 && n.is_sign_negative() {
                "(-0.0)".to_string()
            } else {
                format!("({n:?})")
            }
        }
        MirExpr::BoolLit(b) => b.to_string(),
        MirExpr::StrLit(s) => emit_cs_str_lit(s),
        MirExpr::UnitLit => "0".to_string(),
        MirExpr::Var(name) => format!("v_{}", sanitize_ident(name)),
        MirExpr::Unary { op, expr: inner } => {
            let ie = emit_cs_expr(inner);
            match op {
                UnOp::Neg => format!("(-({ie}))"),
                UnOp::Not => format!("(!({ie}))"),
                UnOp::BitNot => format!("JsRt.BitNot({ie})"),
            }
        }
        MirExpr::Binary { op, lhs, rhs } => {
            let l = emit_cs_expr(lhs);
            let r_raw = emit_cs_expr(rhs);
            let r = if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) && l == r_raw
                && (matches!(lhs.as_ref(), MirExpr::Var(_) | MirExpr::RecordGet { .. })
                    || matches!(lhs.as_ref(), MirExpr::NumLit(n) if n.is_nan() || n.is_infinite()))
            {
                format!("JsRt.Id({r_raw})")
            } else {
                r_raw
            };
            match op {
                BinOp::Add => format!("(({l}) + ({r}))"),
                BinOp::StrConcat => format!("JsRt.StrConcat({l}, {r})"),
                BinOp::Sub => format!("(({l}) - ({r}))"),
                BinOp::Mul => format!("(({l}) * ({r}))"),
                BinOp::Div => format!("(({l}) / ({r}))"),
                BinOp::Rem => format!("(({l}) % ({r}))"),
                BinOp::Eq => format!("(({l}) == ({r}))"),
                BinOp::Ne => format!("(({l}) != ({r}))"),
                BinOp::Lt => format!("(({l}) < ({r}))"),
                BinOp::Le => format!("(({l}) <= ({r}))"),
                BinOp::Gt => format!("(({l}) > ({r}))"),
                BinOp::Ge => format!("(({l}) >= ({r}))"),
                BinOp::And => format!("(({l}) && ({r}))"),
                BinOp::Or => format!("(({l}) || ({r}))"),
                BinOp::BitAnd => format!("JsRt.BitAnd({l}, {r})"),
                BinOp::BitOr => format!("JsRt.BitOr({l}, {r})"),
                BinOp::BitXor => format!("JsRt.BitXor({l}, {r})"),
                BinOp::Shl => format!("JsRt.Shl({l}, {r})"),
                BinOp::ShrSigned => format!("JsRt.ShrS({l}, {r})"),
                BinOp::ShrUnsigned => format!("JsRt.ShrU({l}, {r})"),
            }
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => format!(
            "(({}) ? ({}) : ({}))",
            emit_cs_expr(cond),
            emit_cs_expr(then_e),
            emit_cs_expr(else_e)
        ),
        MirExpr::Call { callee, args } => {
            let a: Vec<String> = args.iter().map(emit_cs_expr).collect();
            format!("fn_{}({})", sanitize_ident(callee), a.join(", "))
        }
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => {
            let cap_vals: Vec<String> = captures.iter().map(|(_, e)| emit_cs_expr(e)).collect();
            let env_new = format!(
                "new Rec_{}({})",
                sanitize_ident(env_record),
                cap_vals.join(", ")
            );
            let lam_params: Vec<String> = param_types
                .iter()
                .enumerate()
                .map(|(i, t)| format!("{} a_{i}", cs_type(t)))
                .collect();
            let mut call_args = vec!["cap_env".to_string()];
            for i in 0..param_types.len() {
                call_args.push(format!("a_{i}"));
            }
            let clo_ty = cs_type(&MirType::Closure {
                params: param_types.clone(),
                ret: Box::new(ret_type.clone()),
            });
            let fn_sym = format!("fn_{}", sanitize_ident(func_name));
            format!(
                "((Func<{clo_ty}>)(() => {{ var cap_env = {env_new}; return ({clo_ty})(({}) => {fn_sym}({})); }})).Invoke()",
                lam_params.join(", "),
                call_args.join(", ")
            )
        }
        MirExpr::CallClosure { closure, args, .. } => {
            let a: Vec<String> = args.iter().map(emit_cs_expr).collect();
            format!("({}).Invoke({})", emit_cs_expr(closure), a.join(", "))
        }
        MirExpr::AllocArray { elem_ty, elems } => {
            let vals: Vec<String> = elems.iter().map(emit_cs_expr).collect();
            format!("new List<{}> {{ {} }}", cs_type(elem_ty), vals.join(", "))
        }
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => {
            format!(
                "JsRt.ArrGet<{}>({}, {})",
                cs_type(elem_ty),
                emit_cs_expr(array),
                emit_cs_expr(index)
            )
        }
        MirExpr::ArrayLen { array } => format!("((double)({}).Count)", emit_cs_expr(array)),
        MirExpr::StrLen { str_expr } => format!("((double)({}).Length)", emit_cs_expr(str_expr)),
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => {
            let fvals: Vec<String> = fields.iter().map(|(_, v)| emit_cs_expr(v)).collect();
            format!(
                "new Rec_{}({})",
                sanitize_ident(record_name),
                fvals.join(", ")
            )
        }
        MirExpr::RecordGet { record, field, .. } => {
            format!("({}).f_{}", emit_cs_expr(record), sanitize_ident(field))
        }
    }
}

pub(crate) const CSHARP_RUNTIME_HEADER: &str = r#"// Generated by babel-js verified compiler (C# 13 / .NET 9 target)
using System;
using System.Collections.Generic;
using System.Globalization;

public static class JsRt {
    public static T Id<T>(T x) => x;

    public static uint ToUint32(double x) {
        if (!double.IsFinite(x) || x == 0.0) {
            return 0u;
        }
        double r = Math.Truncate(x) % 4294967296.0;
        if (r < 0.0) {
            r += 4294967296.0;
        }
        return (uint)r;
    }

    public static int ToInt32(double x) => unchecked((int)ToUint32(x));
    public static double BitNot(double a) => (double)(~ToInt32(a));
    public static double BitAnd(double a, double b) => (double)(ToInt32(a) & ToInt32(b));
    public static double BitOr(double a, double b) => (double)(ToInt32(a) | ToInt32(b));
    public static double BitXor(double a, double b) => (double)(ToInt32(a) ^ ToInt32(b));

    public static double Shl(double a, double b) {
        int shift = (int)(ToUint32(b) & 31u);
        return (double)unchecked(ToInt32(a) << shift);
    }

    public static double ShrS(double a, double b) {
        int shift = (int)(ToUint32(b) & 31u);
        return (double)(ToInt32(a) >> shift);
    }

    public static double ShrU(double a, double b) {
        int shift = (int)(ToUint32(b) & 31u);
        return (double)(ToUint32(a) >> shift);
    }

    public static T ArrGet<T>(List<T> arr, double idx) {
        if (arr == null || !double.IsFinite(idx) || idx < 0.0 || Math.Truncate(idx) != idx || idx >= (double)arr.Count) {
            Console.Error.WriteLine("Deterministic trap: array index out of bounds");
            Environment.Exit(101);
        }
        int i = (int)idx;
        if (i < 0 || i >= arr.Count) {
            Console.Error.WriteLine("Deterministic trap: array index out of bounds");
            Environment.Exit(101);
        }
        return arr[i];
    }

    public static void ArrSet<T>(List<T> arr, double idx, T val) {
        if (arr == null || !double.IsFinite(idx) || idx < 0.0 || Math.Truncate(idx) != idx || idx >= (double)arr.Count) {
            Console.Error.WriteLine("Deterministic trap: array index out of bounds");
            Environment.Exit(101);
        }
        int i = (int)idx;
        if (i < 0 || i >= arr.Count) {
            Console.Error.WriteLine("Deterministic trap: array index out of bounds");
            Environment.Exit(101);
        }
        arr[i] = val;
    }

    public static string StrConcat(string a, string b) => a + b;

    public static string FmtNum(double n) {
        if (double.IsNaN(n)) return "NaN";
        if (double.IsPositiveInfinity(n)) return "Infinity";
        if (double.IsNegativeInfinity(n)) return "-Infinity";
        if (n == 0.0) return "0";
        bool neg = double.IsNegative(n);
        double absN = Math.Abs(n);
        string raw = absN.ToString("G", CultureInfo.InvariantCulture);
        int epos = raw.IndexOfAny(new char[] { 'e', 'E' });
        string mant = epos < 0 ? raw : raw.Substring(0, epos);
        int expVal = epos < 0 ? 0 : int.Parse(raw.Substring(epos + 1), CultureInfo.InvariantCulture);
        int dpos = mant.IndexOf('.');
        string digits;
        int decExp = expVal;
        if (dpos >= 0) {
            digits = mant.Substring(0, dpos) + mant.Substring(dpos + 1);
            decExp -= (mant.Length - 1 - dpos);
        } else {
            digits = mant;
        }
        int start = 0;
        while (digits.Length - start > 1 && digits[start] == '0') start++;
        int end = digits.Length;
        while (end - start > 1 && digits[end - 1] == '0') {
            end--;
            decExp++;
        }
        digits = digits.Substring(start, end - start);
        int k = digits.Length;
        int nPos = decExp + k;
        string body;
        if (k <= nPos && nPos <= 21) {
            body = digits + new string('0', nPos - k);
        } else if (0 < nPos && nPos <= 21) {
            body = digits.Substring(0, nPos) + "." + digits.Substring(nPos);
        } else if (-6 < nPos && nPos <= 0) {
            body = "0." + new string('0', -nPos) + digits;
        } else {
            int sciE = nPos - 1;
            char signCh = sciE >= 0 ? '+' : '-';
            int absE = Math.Abs(sciE);
            if (k == 1) {
                body = digits + "e" + signCh + absE.ToString(CultureInfo.InvariantCulture);
            } else {
                body = digits.Substring(0, 1) + "." + digits.Substring(1) + "e" + signCh + absE.ToString(CultureInfo.InvariantCulture);
            }
        }
        return neg ? ("-" + body) : body;
    }
}

"#;
