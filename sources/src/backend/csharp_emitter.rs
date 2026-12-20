//! Self-contained C# 13 / .NET 9 emitter (`emit_csharp_program`) and `dotnet` builder/runner.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::backend::parse_process_output;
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
        emit_cs_stmt(&func.body, &mut out, 8);
        match func.ret_ty {
            MirType::Num => out.push_str("        return 0.0;\n"),
            MirType::Bool => out.push_str("        return false;\n"),
            MirType::Str => out.push_str("        return \"\";\n"),
            MirType::Unit => {}
            _ => out.push_str("        return default!;\n"),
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
    <WarningLevel>0</WarningLevel>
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
    let run = Command::new(dotnet_bin)
        .arg(&dll_path)
        .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
        .output()
        .map_err(|e| format!("Failed to run compiled C# assembly: {e}"))?;

    let snap = parse_process_output(
        run.status.code(),
        &String::from_utf8_lossy(&run.stdout),
        &String::from_utf8_lossy(&run.stderr),
    );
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

fn emit_cs_stmt(stmt: &MirStmt, out: &mut String, indent: usize) {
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
            let _ = writeln!(
                out,
                "{pad}v_{} = {};",
                sanitize_ident(name),
                emit_cs_expr(value)
            );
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
            let _ = writeln!(
                out,
                "{pad}({}).f_{} = {};",
                emit_cs_expr(record),
                sanitize_ident(field),
                emit_cs_expr(value)
            );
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
            emit_cs_stmt(s1, out, indent);
            emit_cs_stmt(s2, out, indent);
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let _ = writeln!(out, "{pad}if ({}) {{", emit_cs_expr(cond));
            emit_cs_stmt(then_s, out, indent + 4);
            if *else_s.as_ref() == MirStmt::Skip {
                let _ = writeln!(out, "{pad}}}");
            } else {
                let _ = writeln!(out, "{pad}}} else {{");
                emit_cs_stmt(else_s, out, indent + 4);
                let _ = writeln!(out, "{pad}}}");
            }
        }
        MirStmt::While { cond, step, body } => {
            let step_clause = match step.as_deref() {
                None => String::new(),
                Some(MirStmt::Assign { name, value }) => {
                    format!("v_{} = {}", sanitize_ident(name), emit_cs_expr(value))
                }
                Some(MirStmt::RecordSet {
                    record,
                    field,
                    value,
                    ..
                }) => format!(
                    "({}).f_{} = {}",
                    emit_cs_expr(record),
                    sanitize_ident(field),
                    emit_cs_expr(value)
                ),
                Some(other) => {
                    let mut inner = String::new();
                    emit_cs_stmt(other, &mut inner, 0);
                    format!("((Action)(() => {{ {} }}))()", inner.trim())
                }
            };
            let _ = writeln!(out, "{pad}for (; {}; {step_clause}) {{", emit_cs_expr(cond));
            emit_cs_stmt(body, out, indent + 4);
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
        MirExpr::StrLit(s) => format!("{s:?}"),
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
            let r = emit_cs_expr(rhs);
            match op {
                BinOp::Add | BinOp::StrConcat => format!("(({l}) + ({r}))"),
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
        MirExpr::ArrayGet { array, index, .. } => {
            format!(
                "JsRt.ArrGet({}, {})",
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

const CSHARP_RUNTIME_HEADER: &str = r#"// Generated by babel-js verified compiler (C# 13 / .NET 9 target)
using System;
using System.Collections.Generic;
using System.Globalization;

public static class JsRt {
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

    public static string FmtNum(double n) {
        if (double.IsNaN(n)) return "NaN";
        if (double.IsPositiveInfinity(n)) return "Infinity";
        if (double.IsNegativeInfinity(n)) return "-Infinity";
        if (n == 0.0) return "0";
        if (Math.Truncate(n) == n && Math.Abs(n) <= 9007199254740991.0) {
            return n.ToString("F0", CultureInfo.InvariantCulture);
        }
        return n.ToString(CultureInfo.InvariantCulture);
    }
}

"#;
