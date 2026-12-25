//! Byte-Identical `JS <=> C++20 / C# 13` Bidirectional Lens, Live Target Decompilers,
//! and Pool-Coupled `compact.rt` CST Codec (`Phase 6`, `sources/src/backend/roundtrip.rs`).
//!
//! Architecture (`docs/verification-plan/06-roundtrip-bijective-design.md`):
//! 1. **Lossless CST Lexer (`lex_js_lossless_cst`):** Partitions raw `js_bytes: &[u8]` into
//!    `(has_bom, crlf_mode, pieces: Vec<(leading_trivia, token_bytes)>, trailing_trivia)` such
//!    that concatenating all trivia and token slices reproduces `js_bytes` **bit-for-bit**.
//! 2. **Live Target Decompilation (`parse_emitted_cpp_to_mir` & `parse_emitted_csharp_to_mir`):**
//!    Parses the **live executable C++20 / C# 13 code** (structs/classes, functions/methods,
//!    statements, expressions, and types) back into `MirProgram` *without* reading any footer
//!    comment (`parse_emitted_cpp_to_mir(&emit_cpp_program(m)?) == Ok(m)`).
//! 3. **Pool-Coupled `BJR1` `compact.rt` Complement:** Encodes identifier, numeric, and string
//!    tokens as compact indices into the `MirProgram` symbol/literal pools (`0x80..=0x82`),
//!    keywords/punctuation as 1-byte canonical opcodes (`0x01..=0x2B`), and folded tokens as
//!    length-framed slices (`0x90`), sealed with `RoundtripSealInputs` SHA-256.
//! 4. **Reverse Pipeline (`reverse_cpp_to_js` & `reverse_csharp_to_js`):**
//!    - Splits `(live_body, footer)` and rejects malformed/duplicate/trailing footers;
//!    - Decompiles `live_body` directly to `M_recovered: MirProgram`;
//!    - Rebuilds the `(ident_pool, num_pool, str_pool)` from `M_recovered` and decodes the CST;
//!    - Re-compiles the reconstructed JS forward under `opt_tier` and enforces **both**
//!      `M_recompiled == M_recovered` and `T_reemitted_live == live_body` + SHA-256 seal parity
//!      (100% immune to Shadow-Comment Desync!).

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;

use babel_js_roundtrip_verify::codecs::{
    decode_compact_u32, decode_framed_bytes, encode_compact_u32, encode_framed_bytes, hex_encode,
    sha256_bytes, RoundtripSealInputs,
};
use babel_js_roundtrip_verify::net_outline::{
    independent_sanitize_ident, split_and_parse_footer, FOOTER_BEGIN_PREFIX, FOOTER_DATA_PREFIX,
    FOOTER_END_LINE, FOOTER_SEAL_PREFIX,
};

use crate::backend::cpp_emitter::{emit_cpp_program, CPP_RUNTIME_PRELUDE};
use crate::backend::csharp_emitter::{emit_csharp_program, CSHARP_RUNTIME_HEADER};
use crate::frontend::{parse_program, typecheck_program};
use crate::ir::lower::seq_from_vec;
use crate::ir::{
    lower_to_mir, BinOp, MirExpr, MirFunction, MirProgram, MirStmt, MirType, RecordDef, UnOp,
};
use crate::opt::optimize_with_z3_gate;
use crate::verify::verify_axioms_against_allowlist;

// ============================================================================
// 1. Inverse `'Z'`-Escaped Identifier Decoder (`unsanitize_ident`)
// ============================================================================

/// Invert `sanitize_ident` (`Phase4TeamA.decodeSanitized`), rejecting any non-canonical
/// escape, odd hex nibble, or unescaped `"__"` double underscore.
pub fn unsanitize_ident(sanitized: &str) -> Result<String, String> {
    if sanitized.contains("__") {
        return Err(format!(
            "InvalidSanitizedIdent: reserved double underscore in '{sanitized}'"
        ));
    }
    let bytes = sanitized.as_bytes();
    let mut raw = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    let nibble = |b: u8| -> Result<u8, String> {
        match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            other => Err(format!(
                "InvalidSanitizedHexNibble: 0x{other:02x} in '{sanitized}'"
            )),
        }
    };
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'Z' {
            if i + 1 >= bytes.len() {
                return Err(format!("TruncatedZEscape in '{sanitized}'"));
            }
            if bytes[i + 1] == b'Z' {
                raw.push(b'Z');
                i += 2;
            } else {
                if i + 2 >= bytes.len() {
                    return Err(format!("TruncatedZHexEscape in '{sanitized}'"));
                }
                let hi = nibble(bytes[i + 1])?;
                let lo = nibble(bytes[i + 2])?;
                raw.push((hi << 4) | lo);
                i += 3;
            }
        } else {
            raw.push(b);
            i += 1;
        }
    }
    let decoded = String::from_utf8(raw).map_err(|e| format!("InvalidUtf8InUnsanitize: {e}"))?;
    if independent_sanitize_ident(&decoded) != sanitized {
        return Err(format!(
            "NonCanonicalSanitizedIdent: '{sanitized}' is not canonical for '{decoded}'"
        ));
    }
    Ok(decoded)
}

// ============================================================================
// 2. Deterministic `MirProgram` Pool Extraction (Coupling Live Target <-> CST)
// ============================================================================

/// Canonical symbol & literal pools extracted deterministically from a `MirProgram`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MirCoupledPools {
    /// Sorted unique raw identifiers (function names, record names, field names, local stems).
    pub idents: Vec<String>,
    /// Sorted unique numeric spellings derived from `MirExpr::NumLit` values.
    pub nums: Vec<String>,
    /// Sorted unique raw string literal spellings (`"..."`) derived from `MirExpr::StrLit`.
    pub strs: Vec<String>,
}

fn extract_source_var_stem(mir_var: &str) -> Option<&str> {
    if let Some(rest) = mir_var.strip_prefix("p_") {
        return Some(rest);
    }
    if let Some(rest) = mir_var.strip_prefix("cp_") {
        return Some(rest);
    }
    for pref in ["v_", "cell_", "cpcell_", "c_"] {
        if let Some(rest) = mir_var.strip_prefix(pref) {
            if let Some((stem, suffix)) = rest.rsplit_once('_') {
                if !stem.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()) {
                    return Some(stem);
                }
            }
        }
    }
    None
}

impl MirCoupledPools {
    /// Extract canonical pools from `prog` so any mutation to live target literals, functions,
    /// records, fields, or variables alters the pool and fails CST decoding or re-emission!
    pub fn from_mir(prog: &MirProgram) -> Self {
        let mut ident_set = BTreeSet::new();
        let mut num_set = BTreeSet::new();
        let mut str_set = BTreeSet::new();

        ident_set.insert("console".to_string());
        ident_set.insert("log".to_string());
        ident_set.insert("length".to_string());
        ident_set.insert("push".to_string());
        ident_set.insert("number".to_string());
        ident_set.insert("boolean".to_string());
        ident_set.insert("string".to_string());
        ident_set.insert("void".to_string());
        ident_set.insert("Array".to_string());

        for r in &prog.records {
            ident_set.insert(r.name.clone());
            for (fname, _) in &r.fields {
                ident_set.insert(fname.clone());
                if let Some(cap_orig) = fname.strip_prefix("cap_") {
                    ident_set.insert(cap_orig.to_string());
                }
            }
        }
        for f in &prog.functions {
            ident_set.insert(f.name.clone());
            for (pname, _) in &f.params {
                ident_set.insert(pname.clone());
                if let Some(stem) = extract_source_var_stem(pname) {
                    ident_set.insert(stem.to_string());
                }
            }
            Self::walk_stmt(&f.body, &mut ident_set, &mut num_set, &mut str_set);
        }

        Self {
            idents: ident_set.into_iter().collect(),
            nums: num_set.into_iter().collect(),
            strs: str_set.into_iter().collect(),
        }
    }

    /// Extract deterministic target-coupled pools from `prog` (lowered from live JS) so C++20
    /// (`BJC1`) and C# 13 (`BJN1`) symbols (`fn_*`, `Rec_*`, `f_*`, `p_*`, `v_*`), float64
    /// literals, and string literals are coupled directly to the live JS AST!
    pub fn from_target_coupled_mir(prog: &MirProgram) -> Self {
        let base = Self::from_mir(prog);
        let mut ident_set: BTreeSet<String> = base.idents.iter().cloned().collect();
        for id in &base.idents {
            let san = independent_sanitize_ident(id);
            ident_set.insert(format!("fn_{san}"));
            ident_set.insert(format!("Rec_{san}"));
            ident_set.insert(format!("f_{san}"));
            ident_set.insert(format!("p_{san}"));
            ident_set.insert(format!("v_{san}"));
        }
        Self {
            idents: ident_set.into_iter().collect(),
            nums: base.nums,
            strs: base.strs,
        }
    }

    fn walk_stmt(
        stmt: &MirStmt,
        idents: &mut BTreeSet<String>,
        nums: &mut BTreeSet<String>,
        strs: &mut BTreeSet<String>,
    ) {
        match stmt {
            MirStmt::Skip | MirStmt::Break | MirStmt::Continue => {}
            MirStmt::Let { name, init, .. } => {
                idents.insert(name.clone());
                if let Some(stem) = extract_source_var_stem(name) {
                    idents.insert(stem.to_string());
                }
                Self::walk_expr(init, idents, nums, strs);
            }
            MirStmt::Assign { name, value } => {
                idents.insert(name.clone());
                if let Some(stem) = extract_source_var_stem(name) {
                    idents.insert(stem.to_string());
                }
                Self::walk_expr(value, idents, nums, strs);
            }
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                Self::walk_expr(array, idents, nums, strs);
                Self::walk_expr(index, idents, nums, strs);
                Self::walk_expr(value, idents, nums, strs);
            }
            MirStmt::ArrayPush { array, value } => {
                Self::walk_expr(array, idents, nums, strs);
                Self::walk_expr(value, idents, nums, strs);
            }
            MirStmt::RecordSet {
                record,
                record_name,
                field,
                value,
            } => {
                idents.insert(record_name.clone());
                idents.insert(field.clone());
                Self::walk_expr(record, idents, nums, strs);
                Self::walk_expr(value, idents, nums, strs);
            }
            MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
                Self::walk_expr(expr, idents, nums, strs);
            }
            MirStmt::Seq(a, b) => {
                Self::walk_stmt(a, idents, nums, strs);
                Self::walk_stmt(b, idents, nums, strs);
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                Self::walk_expr(cond, idents, nums, strs);
                Self::walk_stmt(then_s, idents, nums, strs);
                Self::walk_stmt(else_s, idents, nums, strs);
            }
            MirStmt::While { cond, step, body } => {
                Self::walk_expr(cond, idents, nums, strs);
                if let Some(st) = step {
                    Self::walk_stmt(st, idents, nums, strs);
                }
                Self::walk_stmt(body, idents, nums, strs);
            }
        }
    }

    fn walk_expr(
        expr: &MirExpr,
        idents: &mut BTreeSet<String>,
        nums: &mut BTreeSet<String>,
        strs: &mut BTreeSet<String>,
    ) {
        match expr {
            MirExpr::NumLit(n) => {
                if n.is_finite() {
                    if *n == 0.0 && n.is_sign_negative() {
                        nums.insert("0.0".to_string());
                        nums.insert("0".to_string());
                    } else if n.fract() == 0.0 && n.abs() <= 9_007_199_254_740_991.0 {
                        nums.insert(format!("{n:.0}"));
                        nums.insert(format!("{n:?}"));
                        if *n >= 10.0 {
                            let mut v = *n;
                            let mut exp = 0u32;
                            while v >= 10.0 && (v % 10.0) == 0.0 {
                                v /= 10.0;
                                exp += 1;
                            }
                            if exp > 0 && v.fract() == 0.0 {
                                nums.insert(format!("{v:.0}e{exp}"));
                                nums.insert(format!("{v:.0}E{exp}"));
                            }
                        }
                    } else {
                        nums.insert(format!("{n}"));
                        nums.insert(format!("{n:?}"));
                    }
                }
            }
            MirExpr::BoolLit(_) | MirExpr::UnitLit => {}
            MirExpr::StrLit(s) => {
                strs.insert(format!("{s:?}"));
                let mut sq = String::with_capacity(s.len() + 2);
                sq.push('\'');
                for ch in s.chars() {
                    match ch {
                        '\'' => sq.push_str("\\'"),
                        '\\' => sq.push_str("\\\\"),
                        '\n' => sq.push_str("\\n"),
                        '\r' => sq.push_str("\\r"),
                        '\t' => sq.push_str("\\t"),
                        c => sq.push(c),
                    }
                }
                sq.push('\'');
                strs.insert(sq);
            }
            MirExpr::Var(v) => {
                idents.insert(v.clone());
                if let Some(stem) = extract_source_var_stem(v) {
                    idents.insert(stem.to_string());
                }
            }
            MirExpr::Unary { expr: inner, .. } => Self::walk_expr(inner, idents, nums, strs),
            MirExpr::Binary { lhs, rhs, .. } => {
                Self::walk_expr(lhs, idents, nums, strs);
                Self::walk_expr(rhs, idents, nums, strs);
            }
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                Self::walk_expr(cond, idents, nums, strs);
                Self::walk_expr(then_e, idents, nums, strs);
                Self::walk_expr(else_e, idents, nums, strs);
            }
            MirExpr::Call { callee, args } => {
                idents.insert(callee.clone());
                for a in args {
                    Self::walk_expr(a, idents, nums, strs);
                }
            }
            MirExpr::MakeClosure {
                func_name,
                env_record,
                captures,
                ..
            } => {
                idents.insert(func_name.clone());
                idents.insert(env_record.clone());
                for (k, v) in captures {
                    idents.insert(k.clone());
                    Self::walk_expr(v, idents, nums, strs);
                }
            }
            MirExpr::CallClosure { closure, args, .. } => {
                Self::walk_expr(closure, idents, nums, strs);
                for a in args {
                    Self::walk_expr(a, idents, nums, strs);
                }
            }
            MirExpr::AllocArray { elems, .. } => {
                for el in elems {
                    Self::walk_expr(el, idents, nums, strs);
                }
            }
            MirExpr::ArrayGet { array, index, .. } => {
                Self::walk_expr(array, idents, nums, strs);
                Self::walk_expr(index, idents, nums, strs);
            }
            MirExpr::ArrayLen { array } => Self::walk_expr(array, idents, nums, strs),
            MirExpr::StrLen { str_expr } => Self::walk_expr(str_expr, idents, nums, strs),
            MirExpr::AllocRecord {
                record_name,
                fields,
            } => {
                idents.insert(record_name.clone());
                for (k, v) in fields {
                    idents.insert(k.clone());
                    Self::walk_expr(v, idents, nums, strs);
                }
            }
            MirExpr::RecordGet {
                record,
                record_name,
                field,
                ..
            } => {
                idents.insert(record_name.clone());
                idents.insert(field.clone());
                Self::walk_expr(record, idents, nums, strs);
            }
        }
    }
}

// ============================================================================
// 3. Lossless Concrete Syntax Tree (CST) Lexer & `BJR1` `compact.rt` Codec
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct CstPiece<'a> {
    leading_trivia: &'a [u8],
    token_bytes: &'a [u8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct LosslessJsCst<'a> {
    has_bom: bool,
    crlf_mode: bool,
    pieces: Vec<CstPiece<'a>>,
    trailing_trivia: &'a [u8],
}

fn lex_js_lossless_cst(js_bytes: &[u8]) -> Result<LosslessJsCst<'_>, String> {
    let s_utf8 = std::str::from_utf8(js_bytes).map_err(|e| format!("InvalidUtf8Js: {e}"))?;
    if s_utf8.contains(['\u{2028}', '\u{2029}']) {
        return Err("ForbiddenLineSeparatorInJs: U+2028/U+2029 refused".to_string());
    }
    for (idx, &b) in js_bytes.iter().enumerate() {
        if b == b'\r' && js_bytes.get(idx + 1).copied() != Some(b'\n') {
            return Err(format!("BareCrForbiddenInJs at byte {idx}"));
        }
    }
    let has_bom = js_bytes.starts_with(&[0xEF, 0xBB, 0xBF]);
    let body = if has_bom { &js_bytes[3..] } else { js_bytes };

    let has_crlf = body.windows(2).any(|w| w == b"\r\n");
    let has_bare_lf = body
        .iter()
        .enumerate()
        .any(|(idx, &b)| b == b'\n' && (idx == 0 || body[idx - 1] != b'\r'));
    let crlf_mode = has_crlf && !has_bare_lf;

    let n = body.len();
    let mut i = 0usize;
    let mut pieces = Vec::new();

    loop {
        let trivia_start = i;
        while i < n {
            let b = body[i];
            if b.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if b == 0xE2
                && i + 2 < n
                && body[i + 1] == 0x80
                && (body[i + 2] == 0xA8 || body[i + 2] == 0xA9)
            {
                i += 3;
                continue;
            }
            if b == b'/' && i + 1 < n && body[i + 1] == b'/' {
                i += 2;
                while i < n && body[i] != b'\n' && body[i] != b'\r' {
                    if body[i] == 0xE2
                        && i + 2 < n
                        && body[i + 1] == 0x80
                        && (body[i + 2] == 0xA8 || body[i + 2] == 0xA9)
                    {
                        break;
                    }
                    i += 1;
                }
                continue;
            }
            if b == b'/' && i + 1 < n && body[i + 1] == b'*' {
                i += 2;
                while i + 1 < n && !(body[i] == b'*' && body[i + 1] == b'/') {
                    i += 1;
                }
                if i + 1 >= n {
                    return Err("UnterminatedBlockComment in CST lexer".to_string());
                }
                i += 2;
                continue;
            }
            break;
        }
        let leading_trivia = &body[trivia_start..i];
        if i >= n {
            return Ok(LosslessJsCst {
                has_bom,
                crlf_mode,
                pieces,
                trailing_trivia: leading_trivia,
            });
        }

        let tok_start = i;
        let b = body[i];
        if b == b'"' || b == b'\'' {
            let quote = b;
            i += 1;
            while i < n && body[i] != quote {
                if body[i] == b'\n' || body[i] == b'\r' {
                    return Err("UnescapedLineTerminatorInStringLiteral in CST lexer".to_string());
                }
                if body[i] == b'\\' {
                    if i + 1 >= n {
                        return Err("UnterminatedStringLiteral in CST lexer".to_string());
                    }
                    if body[i + 1] == b'\r' && i + 2 < n && body[i + 2] == b'\n' {
                        i += 3;
                    } else {
                        i += 2;
                    }
                } else {
                    i += 1;
                }
            }
            if i >= n {
                return Err("UnterminatedStringLiteral in CST lexer".to_string());
            }
            i += 1;
        } else if b.is_ascii_digit() {
            if b == b'0' && i + 1 < n && body[i + 1].is_ascii_digit() {
                return Err("StrictModeLeadingZeroNumericLiteralForbidden in CST lexer".to_string());
            }
            while i < n && body[i].is_ascii_digit() {
                i += 1;
            }
            if i + 1 < n && body[i] == b'.' && body[i + 1].is_ascii_digit() {
                i += 1;
                while i < n && body[i].is_ascii_digit() {
                    i += 1;
                }
            }
            if i < n && (body[i] == b'e' || body[i] == b'E') {
                i += 1;
                if i < n && (body[i] == b'+' || body[i] == b'-') {
                    i += 1;
                }
                while i < n && body[i].is_ascii_digit() {
                    i += 1;
                }
            }
        } else if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            while i < n && (body[i].is_ascii_alphanumeric() || body[i] == b'_' || body[i] == b'$') {
                i += 1;
            }
        } else if i + 2 < n && matches!(&body[i..i + 3], b"===" | b"!==" | b">>>") {
            i += 3;
        } else if i + 1 < n
            && matches!(
                &body[i..i + 2],
                b"=>" | b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||" | b"<<" | b">>"
            )
        {
            i += 2;
        } else {
            i += 1;
        }

        pieces.push(CstPiece {
            leading_trivia,
            token_bytes: &body[tok_start..i],
        });
    }
}

fn lex_target_lossless_cst(
    target_bytes: &[u8],
    is_csharp: bool,
) -> Result<LosslessJsCst<'_>, String> {
    let s_utf8 =
        std::str::from_utf8(target_bytes).map_err(|e| format!("InvalidUtf8Target: {e}"))?;
    if s_utf8.contains(['\u{2028}', '\u{2029}']) {
        return Err("ForbiddenLineSeparatorInTarget: U+2028/U+2029 refused".to_string());
    }
    for (idx, &b) in target_bytes.iter().enumerate() {
        if b == b'\r' && target_bytes.get(idx + 1).copied() != Some(b'\n') {
            return Err(format!("BareCrForbiddenInTarget at byte {idx}"));
        }
    }
    let has_bom = target_bytes.starts_with(&[0xEF, 0xBB, 0xBF]);
    let body = if has_bom {
        &target_bytes[3..]
    } else {
        target_bytes
    };

    let has_crlf = body.windows(2).any(|w| w == b"\r\n");
    let has_bare_lf = body
        .iter()
        .enumerate()
        .any(|(idx, &b)| b == b'\n' && (idx == 0 || body[idx - 1] != b'\r'));
    let crlf_mode = has_crlf && !has_bare_lf;

    let n = body.len();
    let mut i = 0usize;
    let mut pieces = Vec::new();

    loop {
        let trivia_start = i;
        while i < n {
            let b = body[i];
            if b.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if b == b'/' && i + 1 < n && body[i + 1] == b'/' {
                i += 2;
                while i < n && body[i] != b'\n' && body[i] != b'\r' {
                    i += 1;
                }
                continue;
            }
            if b == b'/' && i + 1 < n && body[i + 1] == b'*' {
                i += 2;
                while i + 1 < n && !(body[i] == b'*' && body[i + 1] == b'/') {
                    i += 1;
                }
                if i + 1 >= n {
                    return Err("UnterminatedBlockComment in target CST lexer".to_string());
                }
                i += 2;
                continue;
            }
            break;
        }
        let leading_trivia = &body[trivia_start..i];
        if i >= n {
            return Ok(LosslessJsCst {
                has_bom,
                crlf_mode,
                pieces,
                trailing_trivia: leading_trivia,
            });
        }

        let tok_start = i;
        let b = body[i];
        // C# 13 raw string `"""..."""` or `$"""..."""` (`[R36-A-CRIT-02]` Witness D)
        if is_csharp
            && ((b == b'"' && body[i..].starts_with(b"\"\"\""))
                || (b == b'$' && body[i..].starts_with(b"$\"\"\"")))
        {
            let mut quotes = 0usize;
            if b == b'$' {
                i += 1;
            }
            while i < n && body[i] == b'"' {
                quotes += 1;
                i += 1;
            }
            let closing = vec![b'"'; quotes];
            let mut closed = false;
            while i + quotes <= n {
                if &body[i..i + quotes] == closing.as_slice() {
                    i += quotes;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err("UnterminatedRawString in C# CST lexer".to_string());
            }
        } else if is_csharp
            && ((b == b'@' && i + 1 < n && body[i + 1] == b'"')
                || (b == b'@' && body[i..].starts_with(b"@$\""))
                || (b == b'$' && body[i..].starts_with(b"$@\"")))
        {
            i += if body[i..].starts_with(b"@\"") { 2 } else { 3 };
            loop {
                if i >= n {
                    return Err("UnterminatedVerbatimString in C# CST lexer".to_string());
                }
                if body[i] == b'"' {
                    if i + 1 < n && body[i + 1] == b'"' {
                        i += 2;
                    } else {
                        i += 1;
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if !is_csharp && b == b'R' && i + 1 < n && body[i + 1] == b'"' {
            // C++20 raw string literal `R"delim(...)delim"` (`[R36-A-CRIT-02]` Witness D)
            i += 2;
            let delim_start = i;
            while i < n
                && body[i] != b'('
                && body[i] != b'\n'
                && body[i] != b'\r'
                && body[i] != b' '
            {
                i += 1;
            }
            if i >= n || body[i] != b'(' {
                return Err("MalformedCppRawStringDelimiter in C++20 CST lexer".to_string());
            }
            let delim = &body[delim_start..i];
            i += 1;
            let mut end_seq = Vec::with_capacity(delim.len() + 2);
            end_seq.push(b')');
            end_seq.extend_from_slice(delim);
            end_seq.push(b'"');
            let mut closed = false;
            while i + end_seq.len() <= n {
                if &body[i..i + end_seq.len()] == end_seq.as_slice() {
                    i += end_seq.len();
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err("UnterminatedCppRawString in C++20 CST lexer".to_string());
            }
        } else if b == b'"' || b == b'\'' {
            let quote = b;
            i += 1;
            while i < n && body[i] != quote {
                if body[i] == b'\n' || body[i] == b'\r' {
                    return Err(
                        "UnescapedLineTerminatorInTargetStringLiteral in CST lexer".to_string()
                    );
                }
                if body[i] == b'\\' {
                    if i + 1 >= n {
                        return Err("UnterminatedTargetStringLiteral in CST lexer".to_string());
                    }
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i >= n {
                return Err("UnterminatedTargetStringLiteral in CST lexer".to_string());
            }
            i += 1;
        } else if b.is_ascii_digit() {
            // Support C++20 `'digit` separators (`1'000.0`, `0xFF'FF`) (`[R36-A-CRIT-02]` Witness D)
            if b == b'0' && i + 1 < n && matches!(body[i + 1], b'x' | b'X' | b'b' | b'B') {
                i += 2;
                while i < n
                    && (body[i].is_ascii_hexdigit()
                        || (!is_csharp
                            && body[i] == b'\''
                            && i + 1 < n
                            && body[i + 1].is_ascii_hexdigit()))
                {
                    i += 1;
                }
            } else {
                while i < n
                    && (body[i].is_ascii_digit()
                        || (!is_csharp
                            && body[i] == b'\''
                            && i + 1 < n
                            && body[i + 1].is_ascii_digit()))
                {
                    i += 1;
                }
                if i + 1 < n && body[i] == b'.' && body[i + 1].is_ascii_digit() {
                    i += 1;
                    while i < n
                        && (body[i].is_ascii_digit()
                            || (!is_csharp
                                && body[i] == b'\''
                                && i + 1 < n
                                && body[i + 1].is_ascii_digit()))
                    {
                        i += 1;
                    }
                }
                if i < n && (body[i] == b'e' || body[i] == b'E') {
                    i += 1;
                    if i < n && (body[i] == b'+' || body[i] == b'-') {
                        i += 1;
                    }
                    while i < n
                        && (body[i].is_ascii_digit()
                            || (!is_csharp
                                && body[i] == b'\''
                                && i + 1 < n
                                && body[i + 1].is_ascii_digit()))
                    {
                        i += 1;
                    }
                }
            }
            while i < n
                && matches!(
                    body[i],
                    b'u' | b'U' | b'l' | b'L' | b'f' | b'F' | b'd' | b'D' | b'm' | b'M'
                )
            {
                i += 1;
            }
        } else if b.is_ascii_alphabetic() || b == b'_' {
            while i < n && (body[i].is_ascii_alphanumeric() || body[i] == b'_') {
                i += 1;
            }
        } else if i + 1 < n
            && matches!(
                &body[i..i + 2],
                b"::"
                    | b"->"
                    | b"=>"
                    | b"=="
                    | b"!="
                    | b"<="
                    | b">="
                    | b"&&"
                    | b"||"
                    | b"<<"
                    | b">>"
            )
        {
            i += 2;
        } else {
            i += 1;
        }

        pieces.push(CstPiece {
            leading_trivia,
            token_bytes: &body[tok_start..i],
        });
    }
}

const CANONICAL_TOKEN_TABLE: &[&[u8]] = &[
    b"let",      // 0x01
    b"const",    // 0x02
    b"function", // 0x03
    b"return",   // 0x04
    b"if",       // 0x05
    b"else",     // 0x06
    b"while",    // 0x07
    b"for",      // 0x08
    b"break",    // 0x09
    b"continue", // 0x0A
    b"true",     // 0x0B
    b"false",    // 0x0C
    b"type",     // 0x0D
    b"(",        // 0x0E
    b")",        // 0x0F
    b"{",        // 0x10
    b"}",        // 0x11
    b"[",        // 0x12
    b"]",        // 0x13
    b":",        // 0x14
    b";",        // 0x15
    b",",        // 0x16
    b".",        // 0x17
    b"?",        // 0x18
    b"=>",       // 0x19
    b"=",        // 0x1A
    b"===",      // 0x1B
    b"!==",      // 0x1C
    b"<",        // 0x1D
    b"<=",       // 0x1E
    b">",        // 0x1F
    b">=",       // 0x20
    b"+",        // 0x21
    b"-",        // 0x22
    b"*",        // 0x23
    b"/",        // 0x24
    b"%",        // 0x25
    b"!",        // 0x26
    b"~",        // 0x27
    b"&&",       // 0x28
    b"||",       // 0x29
    b"&",        // 0x2A
    b"|",        // 0x2B
    b"^",        // 0x2C
    b"<<",       // 0x2D
    b">>",       // 0x2E
    b">>>",      // 0x2F
];

fn encode_trivia_frame(out: &mut Vec<u8>, trivia: &[u8], crlf_mode: bool) -> Result<(), String> {
    let nl: &[u8] = if crlf_mode { b"\r\n" } else { b"\n" };
    if trivia.is_empty() {
        out.push(0x00);
    } else if trivia == b" " {
        out.push(0x01);
    } else if trivia == nl {
        out.push(0x02);
    } else if trivia.len() == nl.len() + 4
        && trivia.starts_with(nl)
        && &trivia[nl.len()..] == b"    "
    {
        out.push(0x03);
    } else if trivia.len() == nl.len() + 8
        && trivia.starts_with(nl)
        && &trivia[nl.len()..] == b"        "
    {
        out.push(0x04);
    } else {
        out.push(0xFF);
        encode_framed_bytes(out, trivia)?;
    }
    Ok(())
}

fn decode_trivia_frame<'a>(
    bytes: &'a [u8],
    crlf_mode: bool,
    out_js: &mut Vec<u8>,
) -> Result<&'a [u8], String> {
    let Some((&tag, rest)) = bytes.split_first() else {
        return Err("TruncatedTriviaFrame".to_string());
    };
    let nl: &[u8] = if crlf_mode { b"\r\n" } else { b"\n" };
    match tag {
        0x00 => Ok(rest),
        0x01 => {
            out_js.push(b' ');
            Ok(rest)
        }
        0x02 => {
            out_js.extend_from_slice(nl);
            Ok(rest)
        }
        0x03 => {
            out_js.extend_from_slice(nl);
            out_js.extend_from_slice(b"    ");
            Ok(rest)
        }
        0x04 => {
            out_js.extend_from_slice(nl);
            out_js.extend_from_slice(b"        ");
            Ok(rest)
        }
        0xFF => {
            let (raw, r2) = decode_framed_bytes(rest, false)?;
            out_js.extend_from_slice(raw);
            Ok(r2)
        }
        other => Err(format!("InvalidTriviaTag: 0x{other:02x}")),
    }
}

fn encode_magic_cst_payload(
    magic: &[u8; 4],
    cst: &LosslessJsCst<'_>,
    pools: &MirCoupledPools,
    axioms: &[String],
) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(cst.pieces.len() * 3 + 64);
    out.extend_from_slice(magic);
    let flags = u8::from(cst.crlf_mode) | (u8::from(cst.has_bom) << 1);
    out.push(flags);

    let mut sorted_ax = axioms.to_vec();
    sorted_ax.sort();
    sorted_ax.dedup();
    encode_compact_u32(
        &mut out,
        u32::try_from(sorted_ax.len()).map_err(|_| "Too many axioms".to_string())?,
    );
    for ax in &sorted_ax {
        encode_framed_bytes(&mut out, ax.as_bytes())?;
    }

    encode_compact_u32(
        &mut out,
        u32::try_from(cst.pieces.len()).map_err(|_| "Too many CST tokens".to_string())?,
    );

    let ident_map: HashMap<&[u8], u32> = pools
        .idents
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_bytes(), i as u32))
        .collect();
    let num_map: HashMap<&[u8], u32> = pools
        .nums
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_bytes(), i as u32))
        .collect();
    let str_map: HashMap<&[u8], u32> = pools
        .strs
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_bytes(), i as u32))
        .collect();

    for piece in &cst.pieces {
        encode_trivia_frame(&mut out, piece.leading_trivia, cst.crlf_mode)?;
        let tb = piece.token_bytes;
        if let Some(pos) = CANONICAL_TOKEN_TABLE.iter().position(|&k| k == tb) {
            out.push((pos + 1) as u8);
        } else if let Some(&idx) = ident_map.get(tb) {
            out.push(0x80);
            encode_compact_u32(&mut out, idx);
        } else if let Some(&idx) = num_map.get(tb) {
            out.push(0x81);
            encode_compact_u32(&mut out, idx);
        } else if let Some(&idx) = str_map.get(tb) {
            out.push(0x82);
            encode_compact_u32(&mut out, idx);
        } else {
            out.push(0x90);
            encode_framed_bytes(&mut out, tb)?;
        }
    }

    encode_trivia_frame(&mut out, cst.trailing_trivia, cst.crlf_mode)?;
    Ok(out)
}

fn encode_bjr1_payload(
    cst: &LosslessJsCst<'_>,
    pools: &MirCoupledPools,
    axioms: &[String],
) -> Result<Vec<u8>, String> {
    encode_magic_cst_payload(b"BJR1", cst, pools, axioms)
}

fn decode_magic_cst_payload(
    expected_magic: &[u8; 4],
    payload: &[u8],
    pools: &MirCoupledPools,
) -> Result<(Vec<u8>, Vec<String>, bool, bool), String> {
    if payload.len() < 5 || &payload[0..4] != expected_magic {
        return Err(format!(
            "InvalidPayloadMagic: expected '{}'",
            std::str::from_utf8(expected_magic).unwrap_or("????")
        ));
    }
    let flags = payload[4];
    if (flags & !0x03) != 0 {
        return Err(format!("ReservedBjr1Flags: 0x{flags:02x}"));
    }
    let crlf_mode = (flags & 0x01) != 0;
    let has_bom = (flags & 0x02) != 0;

    let mut cur = &payload[5..];
    let (ax_count, rest) = decode_compact_u32(cur, false)?;
    cur = rest;
    let mut axioms: Vec<String> = Vec::with_capacity(ax_count as usize);
    for _ in 0..ax_count {
        let (ab, r2) = decode_framed_bytes(cur, false)?;
        let ax = std::str::from_utf8(ab)
            .map_err(|_| "InvalidUtf8Axiom".to_string())?
            .to_string();
        if let Some(prev) = axioms.last() {
            if prev >= &ax {
                return Err(format!(
                    "NonCanonicalBjr1Axioms: '{prev}' >= '{ax}' (must be sorted & unique)"
                ));
            }
        }
        axioms.push(ax);
        cur = r2;
    }

    let (tok_count, rest) = decode_compact_u32(cur, false)?;
    cur = rest;

    let mut out_js = Vec::with_capacity((tok_count as usize) * 6 + 32);
    if has_bom {
        out_js.extend_from_slice(&[0xEF, 0xBB, 0xBF]);
    }

    for _ in 0..tok_count {
        cur = decode_trivia_frame(cur, crlf_mode, &mut out_js)?;
        let Some((&op, r)) = cur.split_first() else {
            return Err("TruncatedBjr1TokenOp".to_string());
        };
        cur = match op {
            0x01..=0x2F => {
                let tbl_idx = (op - 1) as usize;
                let kw = CANONICAL_TOKEN_TABLE
                    .get(tbl_idx)
                    .ok_or_else(|| format!("InvalidCanonicalTokenOp: 0x{op:02x}"))?;
                out_js.extend_from_slice(kw);
                r
            }
            0x80 => {
                let (idx, r2) = decode_compact_u32(r, false)?;
                let sym = pools.idents.get(idx as usize).ok_or_else(|| {
                    format!(
                        "IdentPoolIndexOutOfBounds: idx={idx}, pool_len={}",
                        pools.idents.len()
                    )
                })?;
                out_js.extend_from_slice(sym.as_bytes());
                r2
            }
            0x81 => {
                let (idx, r2) = decode_compact_u32(r, false)?;
                let num_s = pools.nums.get(idx as usize).ok_or_else(|| {
                    format!(
                        "NumPoolIndexOutOfBounds: idx={idx}, pool_len={}",
                        pools.nums.len()
                    )
                })?;
                out_js.extend_from_slice(num_s.as_bytes());
                r2
            }
            0x82 => {
                let (idx, r2) = decode_compact_u32(r, false)?;
                let str_s = pools.strs.get(idx as usize).ok_or_else(|| {
                    format!(
                        "StrPoolIndexOutOfBounds: idx={idx}, pool_len={}",
                        pools.strs.len()
                    )
                })?;
                out_js.extend_from_slice(str_s.as_bytes());
                r2
            }
            0x90 => {
                let (raw, r2) = decode_framed_bytes(r, false)?;
                out_js.extend_from_slice(raw);
                r2
            }
            other => return Err(format!("UnknownBjr1Opcode: 0x{other:02x}")),
        };
    }

    cur = decode_trivia_frame(cur, crlf_mode, &mut out_js)?;
    if !cur.is_empty() {
        return Err(format!("TrailingBjr1Bytes: {} unconsumed bytes", cur.len()));
    }

    Ok((out_js, axioms, crlf_mode, has_bom))
}

fn decode_bjr1_payload(
    payload: &[u8],
    pools: &MirCoupledPools,
) -> Result<(Vec<u8>, Vec<String>, bool, bool), String> {
    decode_magic_cst_payload(b"BJR1", payload, pools)
}

fn format_roundtrip_artifact(
    live_body: &str,
    target_lang: &str,
    opt_tier: &str,
    seal_bytes: &[u8; 32],
    payload_bytes: &[u8],
) -> String {
    let mut out = String::with_capacity(live_body.len() + payload_bytes.len() * 2 + 256);
    out.push_str(live_body);
    let _ = writeln!(
        out,
        "{FOOTER_BEGIN_PREFIX}target={target_lang} tier={opt_tier}"
    );
    let _ = writeln!(out, "{FOOTER_SEAL_PREFIX}{}", hex_encode(seal_bytes));
    let hex_payload = hex_encode(payload_bytes);
    for chunk in hex_payload.as_bytes().chunks(96) {
        let s = std::str::from_utf8(chunk).unwrap_or_default();
        let _ = writeln!(out, "{FOOTER_DATA_PREFIX}{s}");
    }
    let _ = writeln!(out, "{FOOTER_END_LINE}");
    out
}

// ============================================================================
// 4. Forward Round-Trip Emitters (`JS -> C++20` and `JS -> C# 13`)
// ============================================================================

fn compile_js_bytes_to_mir(
    js_bytes: &[u8],
    z3_path: Option<&Path>,
) -> Result<(MirProgram, String), String> {
    let src_utf8 = std::str::from_utf8(js_bytes).map_err(|e| format!("InvalidUtf8Js: {e}"))?;
    let src_clean = src_utf8.strip_prefix('\u{FEFF}').unwrap_or(src_utf8);
    let parsed = parse_program(src_clean)?;
    typecheck_program(&parsed)?;
    let base_mir = lower_to_mir(&parsed)?;

    let mut allowlist = BTreeSet::new();
    allowlist.insert("host.console.log".to_string());
    let _ = verify_axioms_against_allowlist(&base_mir, &allowlist)?;

    if z3_path.is_some() {
        let (opt_mir, _) = optimize_with_z3_gate(&base_mir, z3_path);
        Ok((opt_mir, "verified-opt".to_string()))
    } else {
        Ok((base_mir, "baseline".to_string()))
    }
}

/// Compile `js_bytes` into freestanding C++20 coupled with a `BJR1` `compact.rt` round-trip footer.
pub fn convert_js_to_cpp_roundtrip(
    js_bytes: &[u8],
    z3_path: Option<&Path>,
) -> Result<String, String> {
    let cst = lex_js_lossless_cst(js_bytes)?;
    let (mir, opt_tier) = compile_js_bytes_to_mir(js_bytes, z3_path)?;
    let live_cpp = emit_cpp_program(&mir)?;
    let pools = MirCoupledPools::from_mir(&mir);
    let payload = encode_bjr1_payload(&cst, &pools, &mir.required_axioms)?;

    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(js_bytes),
        live_target_sha256: sha256_bytes(live_cpp.as_bytes()),
        payload_sha256: sha256_bytes(&payload),
        target_lang: "cpp20".to_string(),
        opt_tier: opt_tier.clone(),
        allowed_axioms: mir.required_axioms.clone(),
        crlf_mode: cst.crlf_mode,
        has_bom: cst.has_bom,
        validator_logic_version: 2,
    };
    let seal = seal_inputs.compute_seal_sha256()?;
    let artifact = format_roundtrip_artifact(&live_cpp, "cpp20", &opt_tier, &seal, &payload);
    // Mandatory `JS <=> C++20` source byte-identity self-gate (`[u8] == [u8]`):
    let recovered_js = reverse_cpp_to_js(&artifact, z3_path)?;
    if recovered_js.as_slice() != js_bytes {
        return Err(format!(
            "JsCppSourceByteIdentityGateFailed: orig_js={} bytes != recovered_js={} bytes",
            js_bytes.len(),
            recovered_js.len()
        ));
    }
    Ok(artifact)
}

/// Compile `js_bytes` into self-contained C# 13 coupled with a `BJR1` `compact.rt` round-trip footer.
pub fn convert_js_to_csharp_roundtrip(
    js_bytes: &[u8],
    z3_path: Option<&Path>,
) -> Result<String, String> {
    let cst = lex_js_lossless_cst(js_bytes)?;
    let (mir, opt_tier) = compile_js_bytes_to_mir(js_bytes, z3_path)?;
    let live_cs = emit_csharp_program(&mir)?;
    let pools = MirCoupledPools::from_mir(&mir);
    let payload = encode_bjr1_payload(&cst, &pools, &mir.required_axioms)?;

    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(js_bytes),
        live_target_sha256: sha256_bytes(live_cs.as_bytes()),
        payload_sha256: sha256_bytes(&payload),
        target_lang: "csharp13".to_string(),
        opt_tier: opt_tier.clone(),
        allowed_axioms: mir.required_axioms.clone(),
        crlf_mode: cst.crlf_mode,
        has_bom: cst.has_bom,
        validator_logic_version: 2,
    };
    let seal = seal_inputs.compute_seal_sha256()?;
    let artifact = format_roundtrip_artifact(&live_cs, "csharp13", &opt_tier, &seal, &payload);
    // Mandatory `JS <=> C# 13` source byte-identity self-gate (`[u8] == [u8]`):
    let recovered_js = reverse_csharp_to_js(&artifact, z3_path)?;
    if recovered_js.as_slice() != js_bytes {
        return Err(format!(
            "JsCsharpSourceByteIdentityGateFailed: orig_js={} bytes != recovered_js={} bytes",
            js_bytes.len(),
            recovered_js.len()
        ));
    }
    Ok(artifact)
}

// ============================================================================
// 5. Reverse Pipelines (`C++20 -> JS` and `C# 13 -> JS`) with Live Decompilation
// ============================================================================

/// Reverse a round-trip C++20 file back to exact original JS bytes, decompiling the live C++20
/// code into `MirProgram` and enforcing mandatory forward re-emission + SHA-256 seal parity.
pub fn reverse_cpp_to_js(cpp_text: &str, z3_path: Option<&Path>) -> Result<Vec<u8>, String> {
    let env = split_and_parse_footer(cpp_text)?;
    if env.target_lang != "cpp20" {
        return Err(format!(
            "TargetLangMismatch in reverse_cpp_to_js: got '{}'",
            env.target_lang
        ));
    }
    // 1. Decompile LIVE C++20 code directly to `MirProgram` (zero footer reading!)
    let recovered_mir = parse_emitted_cpp_to_mir(&env.live_body)?;

    // 2. Rebuild pools from `recovered_mir` and decode `BJR1` CST stream
    let pools = MirCoupledPools::from_mir(&recovered_mir);
    let (js_bytes, declared_axioms, crlf_mode, has_bom) =
        decode_bjr1_payload(&env.payload_bytes, &pools)?;

    // 3. Verify `RoundtripSealInputs` SHA-256 (binding `js_sha256`, `live_target_sha256`, AND `payload_sha256`)
    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(&js_bytes),
        live_target_sha256: sha256_bytes(env.live_body.as_bytes()),
        payload_sha256: sha256_bytes(&env.payload_bytes),
        target_lang: "cpp20".to_string(),
        opt_tier: env.opt_tier.clone(),
        allowed_axioms: declared_axioms.clone(),
        crlf_mode,
        has_bom,
        validator_logic_version: 2,
    };
    seal_inputs.verify_seal(&env.seal_bytes)?;

    // 4. Mandatory forward re-compilation & byte-exact full-artifact `PutGet` lock (`PutGet` + `GetPut`)
    let z3_for_tier = match env.opt_tier.as_str() {
        "verified-opt" => {
            let z = z3_path.ok_or_else(|| {
                "reverse_cpp_to_js: 'verified-opt' tier requires live Z3 oracle".to_string()
            })?;
            Some(z)
        }
        "baseline" => None,
        other => return Err(format!("UnsupportedOptTier: '{other}'")),
    };
    let (re_mir, _) = compile_js_bytes_to_mir(&js_bytes, z3_for_tier)?;
    if re_mir != recovered_mir {
        return Err(
            "DecompiledCppMirMismatch: live C++20 MIR differs from re-compiled JS MIR".to_string(),
        );
    }
    let mut expected_axioms = re_mir.required_axioms.clone();
    expected_axioms.sort();
    expected_axioms.dedup();
    if declared_axioms != expected_axioms {
        return Err(
            "Bjr1AxiomsMismatch: payload declared_axioms differ from actual MIR axioms".to_string(),
        );
    }
    let re_cst = lex_js_lossless_cst(&js_bytes)?;
    let re_payload = encode_bjr1_payload(&re_cst, &pools, &re_mir.required_axioms)?;
    if re_payload != env.payload_bytes {
        return Err(
            "NonCanonicalBjr1Payload: payload bytes differ from canonical re-encoding".to_string(),
        );
    }
    let re_live_cpp = emit_cpp_program(&re_mir)?;
    if re_live_cpp != env.live_body {
        return Err(
            "LiveCppBodyTamperDetected: live C++20 code differs from re-emitted C++20".to_string(),
        );
    }
    let re_full_cpp = format_roundtrip_artifact(
        &re_live_cpp,
        "cpp20",
        &env.opt_tier,
        &env.seal_bytes,
        &re_payload,
    );
    if re_full_cpp != cpp_text {
        return Err(
            "NonCanonicalCppArtifactEnvelope: full C++20 artifact differs from canonical emission"
                .to_string(),
        );
    }

    Ok(js_bytes)
}

/// Reverse a round-trip C# 13 file back to exact original JS bytes, decompiling the live C# 13
/// code into `MirProgram` and enforcing mandatory forward re-emission + SHA-256 seal parity.
pub fn reverse_csharp_to_js(cs_text: &str, z3_path: Option<&Path>) -> Result<Vec<u8>, String> {
    let env = split_and_parse_footer(cs_text)?;
    if env.target_lang != "csharp13" {
        return Err(format!(
            "TargetLangMismatch in reverse_csharp_to_js: got '{}'",
            env.target_lang
        ));
    }
    // 1. Decompile LIVE C# 13 code directly to `MirProgram`
    let recovered_mir = parse_emitted_csharp_to_mir(&env.live_body)?;

    // 2. Rebuild pools from `recovered_mir` and decode `BJR1` CST stream
    let pools = MirCoupledPools::from_mir(&recovered_mir);
    let (js_bytes, declared_axioms, crlf_mode, has_bom) =
        decode_bjr1_payload(&env.payload_bytes, &pools)?;

    // 3. Verify `RoundtripSealInputs` SHA-256 (binding `js_sha256`, `live_target_sha256`, AND `payload_sha256`)
    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(&js_bytes),
        live_target_sha256: sha256_bytes(env.live_body.as_bytes()),
        payload_sha256: sha256_bytes(&env.payload_bytes),
        target_lang: "csharp13".to_string(),
        opt_tier: env.opt_tier.clone(),
        allowed_axioms: declared_axioms.clone(),
        crlf_mode,
        has_bom,
        validator_logic_version: 2,
    };
    seal_inputs.verify_seal(&env.seal_bytes)?;

    // 4. Mandatory forward re-compilation & byte-exact full-artifact `PutGet` lock
    let z3_for_tier = match env.opt_tier.as_str() {
        "verified-opt" => {
            let z = z3_path.ok_or_else(|| {
                "reverse_csharp_to_js: 'verified-opt' tier requires live Z3 oracle".to_string()
            })?;
            Some(z)
        }
        "baseline" => None,
        other => return Err(format!("UnsupportedOptTier: '{other}'")),
    };
    let (re_mir, _) = compile_js_bytes_to_mir(&js_bytes, z3_for_tier)?;
    if re_mir != recovered_mir {
        return Err(
            "DecompiledCsharpMirMismatch: live C# 13 MIR differs from re-compiled JS MIR"
                .to_string(),
        );
    }
    let mut expected_axioms = re_mir.required_axioms.clone();
    expected_axioms.sort();
    expected_axioms.dedup();
    if declared_axioms != expected_axioms {
        return Err(
            "Bjr1AxiomsMismatch: payload declared_axioms differ from actual MIR axioms".to_string(),
        );
    }
    let re_cst = lex_js_lossless_cst(&js_bytes)?;
    let re_payload = encode_bjr1_payload(&re_cst, &pools, &re_mir.required_axioms)?;
    if re_payload != env.payload_bytes {
        return Err(
            "NonCanonicalBjr1Payload: payload bytes differ from canonical re-encoding".to_string(),
        );
    }
    let re_live_cs = emit_csharp_program(&re_mir)?;
    if re_live_cs != env.live_body {
        return Err(
            "LiveCsharpBodyTamperDetected: live C# 13 code differs from re-emitted C# 13"
                .to_string(),
        );
    }
    let re_full_cs = format_roundtrip_artifact(
        &re_live_cs,
        "csharp13",
        &env.opt_tier,
        &env.seal_bytes,
        &re_payload,
    );
    if re_full_cs != cs_text {
        return Err(
            "NonCanonicalCsharpArtifactEnvelope: full C# 13 artifact differs from canonical emission"
                .to_string(),
        );
    }

    Ok(js_bytes)
}

// ============================================================================
// 6. Genuine Live C++20 & C# 13 Decompilers (`Target Code -> MirProgram`)
// ============================================================================

#[derive(Clone, Debug)]
struct TargetDecompCtx {
    records: HashMap<String, Vec<(String, MirType)>>,
    fn_param_types: HashMap<String, Vec<MirType>>,
    fn_ret_types: HashMap<String, MirType>,
    cur_ret_ty: MirType,
    local_types: HashMap<String, MirType>,
    local_renames: HashMap<String, String>,
    cur_block_decls: BTreeSet<String>,
    fn_used_names: std::rc::Rc<std::cell::RefCell<BTreeSet<String>>>,
    seq_temp_exprs: HashMap<String, MirExpr>,
}

impl TargetDecompCtx {
    fn new(
        records: HashMap<String, Vec<(String, MirType)>>,
        fn_param_types: HashMap<String, Vec<MirType>>,
        fn_ret_types: HashMap<String, MirType>,
        cur_ret_ty: MirType,
        params: &[(String, MirType)],
    ) -> Result<Self, String> {
        let mut used = BTreeSet::new();
        for (pn, _) in params {
            if !used.insert(pn.clone()) {
                return Err(format!("DuplicateTargetParamForbidden '{pn}'"));
            }
        }
        let cur_block_decls = used.clone();
        Ok(Self {
            records,
            fn_param_types,
            fn_ret_types,
            cur_ret_ty,
            local_types: params.iter().cloned().collect(),
            local_renames: HashMap::new(),
            cur_block_decls,
            fn_used_names: std::rc::Rc::new(std::cell::RefCell::new(used)),
            seq_temp_exprs: HashMap::new(),
        })
    }

    fn enter_child_block(&self) -> Self {
        let mut child = self.clone();
        child.cur_block_decls.clear();
        child
    }

    fn resolve_local_name(&self, raw_name: &str) -> String {
        self.local_renames
            .get(raw_name)
            .cloned()
            .unwrap_or_else(|| raw_name.to_string())
    }

    fn alloc_cpp_let_name(&mut self, raw_name: String) -> Result<String, String> {
        if !self.cur_block_decls.insert(raw_name.clone()) {
            return Err(format!(
                "DuplicateSameBlockOrParamCppLocalForbidden on '{raw_name}'"
            ));
        }
        let mut used = self.fn_used_names.borrow_mut();
        if used.insert(raw_name.clone()) {
            self.local_renames.remove(&raw_name);
            Ok(raw_name)
        } else {
            let mut idx = 1usize;
            loop {
                let cand = format!("{raw_name}_sh_{idx}");
                if used.insert(cand.clone()) {
                    self.local_renames.insert(raw_name, cand.clone());
                    return Ok(cand);
                }
                idx += 1;
            }
        }
    }

    fn infer_expr_type(&self, e: &MirExpr) -> Result<MirType, String> {
        match e {
            MirExpr::NumLit(_) => Ok(MirType::Num),
            MirExpr::ArrayLen { array } => match self.infer_expr_type(array)? {
                MirType::Array(_) => Ok(MirType::Num),
                other => Err(format!("ArrayLen expects Array, got {other:?}")),
            },
            MirExpr::StrLen { str_expr } => match self.infer_expr_type(str_expr)? {
                MirType::Str => Ok(MirType::Num),
                other => Err(format!("StrLen expects Str, got {other:?}")),
            },
            MirExpr::BoolLit(_) => Ok(MirType::Bool),
            MirExpr::StrLit(_) => Ok(MirType::Str),
            MirExpr::UnitLit => Ok(MirType::Unit),
            MirExpr::Var(v) => {
                self.local_types.get(v).cloned().ok_or_else(|| {
                    format!("Unknown local variable '{v}' during target decompilation")
                })
            }
            MirExpr::Unary { op, expr } => {
                let sub_ty = self.infer_expr_type(expr)?;
                match op {
                    UnOp::Neg | UnOp::BitNot => {
                        if sub_ty != MirType::Num {
                            return Err(format!("Unary {op:?} expects Num, got {sub_ty:?}"));
                        }
                        Ok(MirType::Num)
                    }
                    UnOp::Not => {
                        if sub_ty != MirType::Bool {
                            return Err(format!("Unary Not expects Bool, got {sub_ty:?}"));
                        }
                        Ok(MirType::Bool)
                    }
                }
            }
            MirExpr::Binary { op, lhs, rhs } => {
                let lty = self.infer_expr_type(lhs)?;
                let rty = self.infer_expr_type(rhs)?;
                match op {
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::ShrSigned
                    | BinOp::ShrUnsigned => {
                        if lty != MirType::Num || rty != MirType::Num {
                            return Err(format!(
                                "Numeric binary {op:?} expects (Num, Num), got ({lty:?}, {rty:?})"
                            ));
                        }
                        Ok(MirType::Num)
                    }
                    BinOp::StrConcat => {
                        if lty != MirType::Str || rty != MirType::Str {
                            return Err(format!(
                                "StrConcat expects (Str, Str), got ({lty:?}, {rty:?})"
                            ));
                        }
                        Ok(MirType::Str)
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        if lty != MirType::Num || rty != MirType::Num {
                            return Err(format!(
                                "Order op {op:?} expects (Num, Num), got ({lty:?}, {rty:?})"
                            ));
                        }
                        Ok(MirType::Bool)
                    }
                    BinOp::And | BinOp::Or => {
                        if lty != MirType::Bool || rty != MirType::Bool {
                            return Err(format!(
                                "Boolean op {op:?} expects (Bool, Bool), got ({lty:?}, {rty:?})"
                            ));
                        }
                        Ok(MirType::Bool)
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if lty != rty || matches!(lty, MirType::Unit | MirType::Closure { .. }) {
                            return Err(format!(
                                "Equality op {op:?} expects matching non-void/non-closure types, got ({lty:?}, {rty:?})"
                            ));
                        }
                        Ok(MirType::Bool)
                    }
                }
            }
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                if self.infer_expr_type(cond)? != MirType::Bool {
                    return Err("Ternary condition must have MirType::Bool".to_string());
                }
                let tty = self.infer_expr_type(then_e)?;
                let ety = self.infer_expr_type(else_e)?;
                if tty != ety || tty == MirType::Unit {
                    return Err(format!("Ternary branch type mismatch: {tty:?} vs {ety:?}"));
                }
                Ok(tty)
            }
            MirExpr::Call { callee, args } => {
                let ret_ty = self.fn_ret_types.get(callee).cloned().ok_or_else(|| {
                    format!("Unknown callee '{callee}' during target decompilation")
                })?;
                if let Some(exp_ps) = self.fn_param_types.get(callee) {
                    if exp_ps.len() != args.len() {
                        return Err(format!(
                            "CallArityMismatch on '{callee}': expected {}, got {}",
                            exp_ps.len(),
                            args.len()
                        ));
                    }
                    for (idx, (a, ep)) in args.iter().zip(exp_ps.iter()).enumerate() {
                        let aty = self.infer_expr_type(a)?;
                        if &aty != ep {
                            return Err(format!(
                                "CallArgTypeMismatch on '{callee}' arg {idx}: expected {ep:?}, got {aty:?}"
                            ));
                        }
                    }
                } else {
                    for a in args {
                        let _ = self.infer_expr_type(a)?;
                    }
                }
                Ok(ret_ty)
            }
            MirExpr::MakeClosure {
                func_name,
                env_record,
                captures,
                param_types,
                ret_type,
            } => {
                let rec_fields = self
                    .records
                    .get(env_record)
                    .ok_or_else(|| format!("Unknown closure env record '{env_record}'"))?;
                if rec_fields.len() != captures.len() {
                    return Err(format!(
                        "ClosureEnvArityMismatch on '{env_record}': expected {}, got {}",
                        rec_fields.len(),
                        captures.len()
                    ));
                }
                for ((ck, cv), (fk, fty)) in captures.iter().zip(rec_fields.iter()) {
                    let cty = self.infer_expr_type(cv)?;
                    if ck != fk || &cty != fty {
                        return Err(format!(
                            "ClosureEnvFieldTypeMismatch on '{env_record}.{ck}': expected '{fk}' {fty:?}, got {cty:?}"
                        ));
                    }
                }
                if let Some(fn_ps) = self.fn_param_types.get(func_name) {
                    if fn_ps.len() != param_types.len() + 1
                        || fn_ps[0] != MirType::Record(env_record.clone())
                        || &fn_ps[1..] != param_types.as_slice()
                    {
                        return Err(format!("MakeClosureTargetParamMismatch on '{func_name}'"));
                    }
                } else {
                    return Err(format!("Unknown closure target function '{func_name}'"));
                }
                if self.fn_ret_types.get(func_name) != Some(ret_type) {
                    return Err(format!(
                        "MakeClosureTargetReturnTypeMismatch on '{func_name}'"
                    ));
                }
                Ok(MirType::Closure {
                    params: param_types.clone(),
                    ret: Box::new(ret_type.clone()),
                })
            }
            MirExpr::CallClosure {
                closure,
                args,
                ret_type,
            } => {
                let cty = self.infer_expr_type(closure)?;
                let MirType::Closure { params, ret } = cty else {
                    return Err(format!("CallClosure expects Closure type, got {cty:?}"));
                };
                if params.len() != args.len() || ret.as_ref() != ret_type {
                    return Err("CallClosureSignatureMismatch".to_string());
                }
                for (a, ep) in args.iter().zip(params.iter()) {
                    if &self.infer_expr_type(a)? != ep {
                        return Err("CallClosureArgTypeMismatch".to_string());
                    }
                }
                Ok(ret_type.clone())
            }
            MirExpr::AllocArray { elem_ty, elems } => {
                if *elem_ty == MirType::Unit {
                    return Err("VoidArrayForbiddenInTargetDecompiler".to_string());
                }
                for el in elems {
                    let el_ty = self.infer_expr_type(el)?;
                    if &el_ty != elem_ty {
                        return Err(format!(
                            "AllocArrayElemTypeMismatch: expected {elem_ty:?}, got {el_ty:?}"
                        ));
                    }
                }
                Ok(MirType::Array(Box::new(elem_ty.clone())))
            }
            MirExpr::ArrayGet {
                array,
                index,
                elem_ty,
            } => {
                let aty = self.infer_expr_type(array)?;
                if aty != MirType::Array(Box::new(elem_ty.clone())) {
                    return Err(format!(
                        "ArrayGetTypeMismatch: expected Array({elem_ty:?}), got {aty:?}"
                    ));
                }
                if self.infer_expr_type(index)? != MirType::Num {
                    return Err("ArrayGetIndexMustBeNum".to_string());
                }
                Ok(elem_ty.clone())
            }
            MirExpr::AllocRecord {
                record_name,
                fields,
            } => {
                let rec_fields = self
                    .records
                    .get(record_name)
                    .ok_or_else(|| format!("Unknown record '{record_name}'"))?;
                if rec_fields.len() != fields.len() {
                    return Err(format!("AllocRecordFieldCountMismatch on '{record_name}'"));
                }
                for ((fk, fv), (ek, ety)) in fields.iter().zip(rec_fields.iter()) {
                    let vty = self.infer_expr_type(fv)?;
                    if fk != ek || &vty != ety {
                        return Err(format!(
                            "AllocRecordFieldTypeMismatch on '{record_name}.{fk}': expected '{ek}' {ety:?}, got {vty:?}"
                        ));
                    }
                }
                Ok(MirType::Record(record_name.clone()))
            }
            MirExpr::RecordGet {
                record,
                record_name,
                field,
                field_ty,
            } => {
                let (actual_rec, actual_fty) = self.resolve_record_field(record, field)?;
                if &actual_rec != record_name || &actual_fty != field_ty {
                    return Err(format!("RecordGetTypeMismatch on '{record_name}.{field}'"));
                }
                Ok(field_ty.clone())
            }
        }
    }

    fn validate_simple_stmt_types(&self, stmt: &MirStmt) -> Result<(), String> {
        match stmt {
            MirStmt::Skip
            | MirStmt::Break
            | MirStmt::Continue
            | MirStmt::Let { .. }
            | MirStmt::Assign { .. }
            | MirStmt::Print { .. } => Ok(()),
            MirStmt::ExprStmt(e) => {
                let _ = self.infer_expr_type(e)?;
                Ok(())
            }
            MirStmt::Return(e) => {
                let rty = self.infer_expr_type(e)?;
                if rty != self.cur_ret_ty {
                    return Err(format!(
                        "ReturnTypeMismatch: function returns {:?}, got {rty:?}",
                        self.cur_ret_ty
                    ));
                }
                Ok(())
            }
            MirStmt::RecordSet {
                record,
                record_name,
                field,
                value,
            } => {
                let (actual_rec, exp_fty) = self.resolve_record_field(record, field)?;
                let vty = self.infer_expr_type(value)?;
                if &actual_rec != record_name || vty != exp_fty {
                    return Err(format!(
                        "RecordSetTypeMismatch on '{record_name}.{field}': expected {exp_fty:?}, got {vty:?}"
                    ));
                }
                Ok(())
            }
            MirStmt::ArrayPush { array, value } => {
                let MirType::Array(elem_ty) = self.infer_expr_type(array)? else {
                    return Err("ArrayPushTargetMustBeArray".to_string());
                };
                let vty = self.infer_expr_type(value)?;
                if vty != *elem_ty {
                    return Err(format!(
                        "ArrayPushValueTypeMismatch: expected {elem_ty:?}, got {vty:?}"
                    ));
                }
                Ok(())
            }
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                let MirType::Array(elem_ty) = self.infer_expr_type(array)? else {
                    return Err("ArraySetTargetMustBeArray".to_string());
                };
                if self.infer_expr_type(index)? != MirType::Num {
                    return Err("ArraySetIndexMustBeNum".to_string());
                }
                let vty = self.infer_expr_type(value)?;
                if vty != *elem_ty {
                    return Err(format!(
                        "ArraySetValueTypeMismatch: expected {elem_ty:?}, got {vty:?}"
                    ));
                }
                Ok(())
            }
            MirStmt::Seq(a, b) => {
                self.validate_simple_stmt_types(a)?;
                self.validate_simple_stmt_types(b)
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                if self.infer_expr_type(cond)? != MirType::Bool {
                    return Err("IfCondMustBeBool".to_string());
                }
                self.validate_simple_stmt_types(then_s)?;
                self.validate_simple_stmt_types(else_s)
            }
            MirStmt::While { cond, .. } => {
                if self.infer_expr_type(cond)? != MirType::Bool {
                    return Err("WhileCondMustBeBool".to_string());
                }
                Ok(())
            }
        }
    }

    fn resolve_record_field(
        &self,
        rec_expr: &MirExpr,
        field_raw: &str,
    ) -> Result<(String, MirType), String> {
        let rty = self.infer_expr_type(rec_expr)?;
        let MirType::Record(rec_name) = rty else {
            return Err(format!(
                "Expected Record type on field '{field_raw}', got {rty:?}"
            ));
        };
        let fields = self
            .records
            .get(&rec_name)
            .ok_or_else(|| format!("Unknown record '{rec_name}'"))?;
        let (_, fty) = fields
            .iter()
            .find(|(k, _)| k == field_raw)
            .ok_or_else(|| format!("Unknown field '{field_raw}' on record '{rec_name}'"))?;
        Ok((rec_name, fty.clone()))
    }
}

fn find_matching_delim(s: &str, open_pos: usize, open_b: u8, close_b: u8) -> Result<usize, String> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = open_pos;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == open_b {
            depth += 1;
        } else if b == close_b {
            depth -= 1;
            if depth == 0 {
                return Ok(i);
            }
        }
        i += 1;
    }
    Err(format!(
        "Unclosed delimiter '{}' in target decompiler",
        open_b as char
    ))
}

fn validate_loop_control_enclosed(stmt: &MirStmt, loop_depth: usize) -> Result<(), String> {
    match stmt {
        MirStmt::Break => {
            if loop_depth == 0 {
                Err("UnenclosedBreakStatementForbidden: 'break' outside enclosing loop".to_string())
            } else {
                Ok(())
            }
        }
        MirStmt::Continue => {
            if loop_depth == 0 {
                Err(
                    "UnenclosedContinueStatementForbidden: 'continue' outside enclosing loop"
                        .to_string(),
                )
            } else {
                Ok(())
            }
        }
        MirStmt::Seq(a, b) => {
            validate_loop_control_enclosed(a, loop_depth)?;
            validate_loop_control_enclosed(b, loop_depth)
        }
        MirStmt::If { then_s, else_s, .. } => {
            validate_loop_control_enclosed(then_s, loop_depth)?;
            validate_loop_control_enclosed(else_s, loop_depth)
        }
        MirStmt::While { step, body, .. } => {
            if let Some(st) = step {
                validate_loop_control_enclosed(st, 0)?;
            }
            validate_loop_control_enclosed(body, loop_depth + 1)
        }
        MirStmt::Skip
        | MirStmt::Let { .. }
        | MirStmt::Assign { .. }
        | MirStmt::ArraySet { .. }
        | MirStmt::ArrayPush { .. }
        | MirStmt::RecordSet { .. }
        | MirStmt::Print { .. }
        | MirStmt::ExprStmt(_)
        | MirStmt::Return(_) => Ok(()),
    }
}

fn skip_known_generic_angles(s: &str, lt_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(lt_idx).copied() != Some(b'<') || lt_idx == 0 {
        return None;
    }
    let mut ws = lt_idx;
    while ws > 0 && (bytes[ws - 1].is_ascii_alphanumeric() || bytes[ws - 1] == b'_') {
        ws -= 1;
    }
    if ws == lt_idx {
        return None;
    }
    let head = &s[ws..lt_idx];
    if !matches!(
        head,
        "List"
            | "Func"
            | "Action"
            | "ArrGet"
            | "ArrSet"
            | "vector"
            | "shared_ptr"
            | "function"
            | "js_arr_get"
            | "js_arr_set"
            | "static_cast"
    ) {
        return None;
    }
    find_matching_delim(s, lt_idx, b'<', b'>').ok()
}

fn split_top_level_delim_impl(s: &str, sep: u8, track_angles: bool) -> Vec<&str> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    let bytes = trimmed.as_bytes();
    let mut parts = Vec::new();
    let mut depth_p = 0i32;
    let mut depth_b = 0i32;
    let mut depth_k = 0i32;
    let mut depth_a = 0i32;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == b'<'
            && !track_angles
            && depth_p == 0
            && depth_b == 0
            && depth_k == 0
            && depth_a == 0
        {
            if let Some(close_gt) = skip_known_generic_angles(trimmed, i) {
                i = close_gt + 1;
                continue;
            }
        }
        match b {
            b'(' => depth_p += 1,
            b')' => depth_p -= 1,
            b'{' => depth_b += 1,
            b'}' => depth_b -= 1,
            b'[' => depth_k += 1,
            b']' => depth_k -= 1,
            b'<' if track_angles && depth_p == 0 && depth_b == 0 && depth_k == 0 => depth_a += 1,
            b'>' if track_angles && depth_p == 0 && depth_b == 0 && depth_k == 0 && depth_a > 0 => {
                depth_a -= 1;
            }
            c if c == sep && depth_p == 0 && depth_b == 0 && depth_k == 0 && depth_a == 0 => {
                parts.push(trimmed[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(trimmed[start..].trim());
    parts
}

fn split_top_level_delim(s: &str, sep: u8) -> Vec<&str> {
    split_top_level_delim_impl(s, sep, false)
}

fn split_top_level_type_list(s: &str) -> Vec<&str> {
    split_top_level_delim_impl(s, b',', true)
}

fn is_enclosed_in_parens(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
        return false;
    }
    find_matching_delim(s, 0, b'(', b')') == Ok(bytes.len() - 1)
}

fn find_top_level_ternary(s: &str) -> Option<(usize, usize)> {
    let bytes = s.as_bytes();
    let mut dp = 0i32;
    let mut db = 0i32;
    let mut dk = 0i32;
    let mut i = 0usize;
    let mut q_idx = None;
    let mut tern_depth = 0i32;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => dp += 1,
            b')' => dp -= 1,
            b'{' => db += 1,
            b'}' => db -= 1,
            b'[' => dk += 1,
            b']' => dk -= 1,
            b'?' if dp == 0 && db == 0 && dk == 0 => {
                if q_idx.is_none() {
                    q_idx = Some(i);
                } else {
                    tern_depth += 1;
                }
            }
            b':' if dp == 0 && db == 0 && dk == 0 => {
                if i + 1 < bytes.len() && bytes[i + 1] == b':' {
                    i += 2;
                    continue;
                }
                if let Some(q) = q_idx {
                    if tern_depth == 0 {
                        return Some((q, i));
                    }
                    tern_depth -= 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_top_level_binop(s: &str, allow_mod: bool) -> Option<(&str, &str, &str)> {
    const TIERS_CPP: &[&[&str]] = &[
        &["||"],
        &["&&"],
        &["==", "!="],
        &["<=", ">=", "<", ">"],
        &["+", "-"],
        &["*", "/"],
    ];
    const TIERS_CS: &[&[&str]] = &[
        &["||"],
        &["&&"],
        &["==", "!="],
        &["<=", ">=", "<", ">"],
        &["+", "-"],
        &["*", "/", "%"],
    ];
    let tiers = if allow_mod { TIERS_CS } else { TIERS_CPP };
    let bytes = s.as_bytes();

    // Precompute top-level non-string byte positions (depth == 0)
    let mut is_top = vec![false; bytes.len()];
    let mut dp = 0i32;
    let mut db = 0i32;
    let mut dk = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => dp += 1,
            b')' => dp -= 1,
            b'{' => db += 1,
            b'}' => db -= 1,
            b'[' => dk += 1,
            b']' => dk -= 1,
            _ if dp == 0 && db == 0 && dk == 0 => {
                if b == b'<' {
                    if let Some(close_gt) = skip_known_generic_angles(s, i) {
                        i = close_gt + 1;
                        continue;
                    }
                }
                if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'>' {
                    i += 2;
                    continue;
                }
                if b == b'=' && i + 1 < bytes.len() && bytes[i + 1] == b'>' {
                    i += 2;
                    continue;
                }
                is_top[i] = true;
            }
            _ => {}
        }
        i += 1;
    }

    // Outer loop: lowest precedence tier first (`||` before `&&` before `+`/`-` before `*`/`/`).
    // Inner loop: right-to-left so left-associative chains `a - b - c` split at the rightmost `-` as `(a - b) - c`!
    for tier in tiers {
        for pos in (1..bytes.len()).rev() {
            if !is_top[pos] || bytes[pos - 1] != b' ' {
                continue;
            }
            for &op in *tier {
                let olen = op.len();
                if pos + olen < bytes.len()
                    && (0..olen).all(|k| is_top[pos + k])
                    && &s[pos..pos + olen] == op
                    && bytes[pos + olen] == b' '
                {
                    return Some((s[..pos].trim(), op, s[pos + olen..].trim()));
                }
            }
        }
    }
    None
}

fn find_matching_str_end(s: &str, open_idx: usize) -> Result<usize, String> {
    let bytes = s.as_bytes();
    if open_idx >= bytes.len() || bytes[open_idx] != b'"' {
        return Err("Expected opening '\"'".to_string());
    }
    let mut i = open_idx + 1;
    while i < bytes.len() {
        if bytes[i] == b'\n' || bytes[i] == b'\r' {
            return Err("UnescapedNewlineInsideStringLiteral".to_string());
        }
        if bytes[i] == b'\\' {
            if i + 1 >= bytes.len() {
                return Err("TruncatedStringEscape".to_string());
            }
            if bytes[i + 1] == b'\n' || bytes[i + 1] == b'\r' {
                return Err("NewlineEscapeForbiddenInsideTargetStringLiteral".to_string());
            }
            i += 2;
            continue;
        }
        if bytes[i] == b'"' {
            return Ok(i);
        }
        i += 1;
    }
    Err("UnterminatedStringLiteral".to_string())
}

fn unescape_cpp_str_raw_bytes(lit: &str) -> Result<Vec<u8>, String> {
    let s = lit.trim();
    if s.len() < 2 || !s.starts_with('"') || !s.ends_with('"') {
        return Err(format!("MalformedCppStringLiteral: {s}"));
    }
    if find_matching_str_end(s, 0)? != s.len() - 1 {
        return Err(format!("UnescapedQuoteInsideStringLiteral: {s}"));
    }
    let inner = &s[1..s.len() - 1];
    let bytes = inner.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(inner.len());
    let mut i = 0usize;
    while i < bytes.len() {
        // Reject raw unescaped ISO C++ trigraphs (`??=`, `??/`, `??'`, `??(`, `??)`, `??!`, `??<`, `??>`, `??-`)
        // matching `clang++ -std=c++20 -Wall -Wextra -Werror` (`[-Werror,-Wtrigraphs]`, `[R25-A-HIGH-01]`)!
        if bytes[i] == b'?'
            && i + 2 < bytes.len()
            && bytes[i + 1] == b'?'
            && matches!(
                bytes[i + 2],
                b'=' | b'/' | b'\'' | b'(' | b')' | b'!' | b'<' | b'>' | b'-'
            )
        {
            return Err(format!("CppTrigraphInStringLiteralForbidden: {s}"));
        }
        if bytes[i] == b'\\' {
            i += 1;
            if i >= bytes.len() {
                return Err("TruncatedStringEscape".to_string());
            }
            match bytes[i] {
                b'"' => {
                    out.push(b'"');
                    i += 1;
                }
                b'\'' => {
                    out.push(b'\'');
                    i += 1;
                }
                b'?' => {
                    out.push(b'?');
                    i += 1;
                }
                b'\\' => {
                    out.push(b'\\');
                    i += 1;
                }
                b'a' => {
                    out.push(0x07);
                    i += 1;
                }
                b'b' => {
                    out.push(0x08);
                    i += 1;
                }
                b'f' => {
                    out.push(0x0C);
                    i += 1;
                }
                b'n' => {
                    out.push(b'\n');
                    i += 1;
                }
                b'r' => {
                    out.push(b'\r');
                    i += 1;
                }
                b't' => {
                    out.push(b'\t');
                    i += 1;
                }
                b'v' => {
                    out.push(0x0B);
                    i += 1;
                }
                b'x' => {
                    // ISO C++20 `[lex.ccon]`: `\x` consumes ALL contiguous hex digits!
                    let start_hex = i + 1;
                    let mut end_hex = start_hex;
                    while end_hex < bytes.len() && bytes[end_hex].is_ascii_hexdigit() {
                        end_hex += 1;
                    }
                    if end_hex == start_hex {
                        return Err("InvalidCppHexStringEscape".to_string());
                    }
                    let val32 = u32::from_str_radix(&inner[start_hex..end_hex], 16)
                        .map_err(|_| "CppHexEscapeOverflow".to_string())?;
                    if val32 > 0xFF {
                        return Err(format!(
                            "CppHexEscapeOutOfRange: \\x{}",
                            &inner[start_hex..end_hex]
                        ));
                    }
                    out.push(val32 as u8);
                    i = end_hex;
                }
                b'u' | b'U' => {
                    let hex_len = if bytes[i] == b'u' { 4usize } else { 8usize };
                    if i + hex_len >= bytes.len()
                        || !bytes[i + 1..i + 1 + hex_len]
                            .iter()
                            .all(u8::is_ascii_hexdigit)
                    {
                        return Err("InvalidCppUnicodeEscape".to_string());
                    }
                    let hex = &inner[i + 1..i + 1 + hex_len];
                    let cp = u32::from_str_radix(hex, 16)
                        .map_err(|_| format!("InvalidCppUnicodeEscape: {hex}"))?;
                    let ch = char::from_u32(cp).ok_or_else(|| "InvalidScalar".to_string())?;
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    i += 1 + hex_len;
                }
                b'0'..=b'7' => {
                    let mut len_oct = 1usize;
                    while len_oct < 3
                        && i + len_oct < bytes.len()
                        && matches!(bytes[i + len_oct], b'0'..=b'7')
                    {
                        len_oct += 1;
                    }
                    let oct = &inner[i..i + len_oct];
                    let val32 = u32::from_str_radix(oct, 8)
                        .map_err(|_| format!("InvalidOctalEscape: \\{oct}"))?;
                    if val32 > 255 {
                        return Err(format!("OctalEscapeOutOfRange: \\{oct}"));
                    }
                    out.push(val32 as u8);
                    i += len_oct;
                }
                other => {
                    return Err(format!("UnsupportedCppStringEscape: '\\{}'", other as char));
                }
            }
        } else {
            if bytes[i] == b'"' {
                return Err("UnescapedQuoteInsideStringLiteral".to_string());
            }
            let ch = inner[i..].chars().next().unwrap();
            let mut buf = [0u8; 4];
            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
            i += ch.len_utf8();
        }
    }
    Ok(out)
}

fn unescape_cs_str(lit: &str) -> Result<String, String> {
    let s = lit.trim();
    if s.len() < 2 || !s.starts_with('"') || !s.ends_with('"') {
        return Err(format!("MalformedCsStringLiteral: {s}"));
    }
    if find_matching_str_end(s, 0)? != s.len() - 1 {
        return Err(format!("UnescapedQuoteInsideStringLiteral: {s}"));
    }
    let inner = &s[1..s.len() - 1];
    let bytes = inner.as_bytes();
    let mut utf16_units: Vec<u16> = Vec::with_capacity(inner.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 1;
            if i >= bytes.len() {
                return Err("TruncatedStringEscape".to_string());
            }
            match bytes[i] {
                b'"' => {
                    utf16_units.push(b'"' as u16);
                    i += 1;
                }
                b'\'' => {
                    utf16_units.push(b'\'' as u16);
                    i += 1;
                }
                b'\\' => {
                    utf16_units.push(b'\\' as u16);
                    i += 1;
                }
                b'0' => {
                    // ECMA-334 §6.4.5.6: `\0` is ONLY a single `\0` (C# has NO octal escapes `\1`..`\7`!)
                    utf16_units.push(0);
                    i += 1;
                }
                b'a' => {
                    utf16_units.push(0x0007);
                    i += 1;
                }
                b'b' => {
                    utf16_units.push(0x0008);
                    i += 1;
                }
                b'f' => {
                    utf16_units.push(0x000C);
                    i += 1;
                }
                b'n' => {
                    utf16_units.push(b'\n' as u16);
                    i += 1;
                }
                b'r' => {
                    utf16_units.push(b'\r' as u16);
                    i += 1;
                }
                b't' => {
                    utf16_units.push(b'\t' as u16);
                    i += 1;
                }
                b'v' => {
                    utf16_units.push(0x000B);
                    i += 1;
                }
                b'x' => {
                    // ECMA-334 §6.4.5.6: C# `\x` consumes 1 to 4 greedy hex digits!
                    let start_hex = i + 1;
                    let mut end_hex = start_hex;
                    while end_hex < bytes.len()
                        && end_hex - start_hex < 4
                        && bytes[end_hex].is_ascii_hexdigit()
                    {
                        end_hex += 1;
                    }
                    if end_hex == start_hex {
                        return Err("InvalidCsHexStringEscape".to_string());
                    }
                    let unit = u16::from_str_radix(&inner[start_hex..end_hex], 16)
                        .map_err(|_| "InvalidCsHexStringEscape".to_string())?;
                    utf16_units.push(unit);
                    i = end_hex;
                }
                b'u' => {
                    if i + 4 >= bytes.len()
                        || !bytes[i + 1..i + 5].iter().all(u8::is_ascii_hexdigit)
                    {
                        return Err("InvalidCsUnicodeEscape".to_string());
                    }
                    let unit = u16::from_str_radix(&inner[i + 1..i + 5], 16)
                        .map_err(|_| "InvalidCsUnicodeEscape".to_string())?;
                    utf16_units.push(unit);
                    i += 5;
                }
                b'U' => {
                    if i + 8 >= bytes.len()
                        || !bytes[i + 1..i + 9].iter().all(u8::is_ascii_hexdigit)
                    {
                        return Err("InvalidCsSupplementaryUnicodeEscape".to_string());
                    }
                    let cp = u32::from_str_radix(&inner[i + 1..i + 9], 16)
                        .map_err(|_| "InvalidCsSupplementaryUnicodeEscape".to_string())?;
                    let ch = char::from_u32(cp).ok_or_else(|| "InvalidScalar".to_string())?;
                    let mut u16_buf = [0u16; 2];
                    utf16_units.extend_from_slice(ch.encode_utf16(&mut u16_buf));
                    i += 9;
                }
                other => {
                    return Err(format!("UnsupportedCsStringEscape: '\\{}'", other as char));
                }
            }
        } else {
            if bytes[i] == b'"' {
                return Err("UnescapedQuoteInsideStringLiteral".to_string());
            }
            let ch = inner[i..].chars().next().unwrap();
            let mut u16_buf = [0u16; 2];
            utf16_units.extend_from_slice(ch.encode_utf16(&mut u16_buf));
            i += ch.len_utf8();
        }
    }
    String::from_utf16(&utf16_units).map_err(|_| "LoneUtf16SurrogateInCsString".to_string())
}

fn prefix_preview(s: &str, max_chars: usize) -> String {
    s.chars().take(max_chars).collect()
}

fn parse_target_double_lit(raw: &str) -> Option<f64> {
    let t = raw.trim();
    if !(t.contains('.') || t.contains('e') || t.contains('E')) {
        return None;
    }
    let val = t.parse::<f64>().ok().filter(|n| n.is_finite())?;
    if val == 0.0 {
        let mantissa = t.split(['e', 'E']).next().unwrap_or(t);
        if mantissa.bytes().any(|b| b.is_ascii_digit() && b != b'0') {
            return None;
        }
    }
    Some(val)
}

fn parse_cs_double_lit(raw: &str) -> Option<f64> {
    let t = raw.trim();
    if let Some(dot_pos) = t.find('.') {
        let before = t[..dot_pos].trim_start_matches(['+', '-']);
        let after = &t[dot_pos + 1..];
        if before.is_empty()
            || !before.bytes().all(|b| b.is_ascii_digit())
            || after.is_empty()
            || !after.as_bytes()[0].is_ascii_digit()
        {
            return None;
        }
    }
    parse_target_double_lit(t)
}

fn check_cpp_mir_type_structs_visible(
    ty: &MirType,
    vis_structs: &BTreeSet<String>,
) -> Result<(), String> {
    match ty {
        MirType::Num | MirType::Bool | MirType::Str | MirType::Unit => Ok(()),
        MirType::Array(elem) => check_cpp_mir_type_structs_visible(elem, vis_structs),
        MirType::Record(rname) => {
            if vis_structs.contains(rname) {
                Ok(())
            } else {
                Err(format!(
                    "UndeclaredCppStructTypeForbidden: 'Rec_{}' used before struct declaration/definition",
                    independent_sanitize_ident(rname)
                ))
            }
        }
        MirType::Closure { params, ret } => {
            for p in params {
                check_cpp_mir_type_structs_visible(p, vis_structs)?;
            }
            check_cpp_mir_type_structs_visible(ret, vis_structs)
        }
    }
}

fn check_cpp_expr_structs_visible(
    expr: &MirExpr,
    vis_structs: &BTreeSet<String>,
) -> Result<(), String> {
    match expr {
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => Ok(()),
        MirExpr::Unary { expr: inner, .. }
        | MirExpr::ArrayLen { array: inner }
        | MirExpr::StrLen { str_expr: inner } => check_cpp_expr_structs_visible(inner, vis_structs),
        MirExpr::Binary { lhs, rhs, .. } => {
            check_cpp_expr_structs_visible(lhs, vis_structs)?;
            check_cpp_expr_structs_visible(rhs, vis_structs)
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            check_cpp_expr_structs_visible(cond, vis_structs)?;
            check_cpp_expr_structs_visible(then_e, vis_structs)?;
            check_cpp_expr_structs_visible(else_e, vis_structs)
        }
        MirExpr::Call { args, .. } => {
            for a in args {
                check_cpp_expr_structs_visible(a, vis_structs)?;
            }
            Ok(())
        }
        MirExpr::MakeClosure {
            env_record,
            captures,
            param_types,
            ret_type,
            ..
        } => {
            if !vis_structs.contains(env_record) {
                return Err(format!(
                    "UndeclaredCppStructTypeForbidden: 'Rec_{}'",
                    independent_sanitize_ident(env_record)
                ));
            }
            for (_, ce) in captures {
                check_cpp_expr_structs_visible(ce, vis_structs)?;
            }
            for pt in param_types {
                check_cpp_mir_type_structs_visible(pt, vis_structs)?;
            }
            check_cpp_mir_type_structs_visible(ret_type, vis_structs)
        }
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => {
            check_cpp_expr_structs_visible(closure, vis_structs)?;
            for a in args {
                check_cpp_expr_structs_visible(a, vis_structs)?;
            }
            check_cpp_mir_type_structs_visible(ret_type, vis_structs)
        }
        MirExpr::AllocArray { elem_ty, elems } => {
            check_cpp_mir_type_structs_visible(elem_ty, vis_structs)?;
            for el in elems {
                check_cpp_expr_structs_visible(el, vis_structs)?;
            }
            Ok(())
        }
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => {
            check_cpp_mir_type_structs_visible(elem_ty, vis_structs)?;
            check_cpp_expr_structs_visible(array, vis_structs)?;
            check_cpp_expr_structs_visible(index, vis_structs)
        }
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => {
            if !vis_structs.contains(record_name) {
                return Err(format!(
                    "UndeclaredCppStructTypeForbidden: 'Rec_{}'",
                    independent_sanitize_ident(record_name)
                ));
            }
            for (_, fe) in fields {
                check_cpp_expr_structs_visible(fe, vis_structs)?;
            }
            Ok(())
        }
        MirExpr::RecordGet {
            record,
            record_name,
            field_ty,
            ..
        } => {
            if !vis_structs.contains(record_name) {
                return Err(format!(
                    "UndeclaredCppStructTypeForbidden: 'Rec_{}'",
                    independent_sanitize_ident(record_name)
                ));
            }
            check_cpp_mir_type_structs_visible(field_ty, vis_structs)?;
            check_cpp_expr_structs_visible(record, vis_structs)
        }
    }
}

fn check_cpp_stmt_structs_visible(
    stmt: &MirStmt,
    vis_structs: &BTreeSet<String>,
) -> Result<(), String> {
    match stmt {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => Ok(()),
        MirStmt::Let { ty, init, .. } => {
            check_cpp_mir_type_structs_visible(ty, vis_structs)?;
            check_cpp_expr_structs_visible(init, vis_structs)
        }
        MirStmt::Assign { value, .. } => check_cpp_expr_structs_visible(value, vis_structs),
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            check_cpp_expr_structs_visible(array, vis_structs)?;
            check_cpp_expr_structs_visible(index, vis_structs)?;
            check_cpp_expr_structs_visible(value, vis_structs)
        }
        MirStmt::ArrayPush { array, value } => {
            check_cpp_expr_structs_visible(array, vis_structs)?;
            check_cpp_expr_structs_visible(value, vis_structs)
        }
        MirStmt::RecordSet {
            record,
            record_name,
            value,
            ..
        } => {
            if !vis_structs.contains(record_name) {
                return Err(format!(
                    "UndeclaredCppStructTypeForbidden: 'Rec_{}'",
                    independent_sanitize_ident(record_name)
                ));
            }
            check_cpp_expr_structs_visible(record, vis_structs)?;
            check_cpp_expr_structs_visible(value, vis_structs)
        }
        MirStmt::Print { expr, ty } => {
            check_cpp_mir_type_structs_visible(ty, vis_structs)?;
            check_cpp_expr_structs_visible(expr, vis_structs)
        }
        MirStmt::ExprStmt(e) | MirStmt::Return(e) => check_cpp_expr_structs_visible(e, vis_structs),
        MirStmt::Seq(a, b) => {
            check_cpp_stmt_structs_visible(a, vis_structs)?;
            check_cpp_stmt_structs_visible(b, vis_structs)
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            check_cpp_expr_structs_visible(cond, vis_structs)?;
            check_cpp_stmt_structs_visible(then_s, vis_structs)?;
            check_cpp_stmt_structs_visible(else_s, vis_structs)
        }
        MirStmt::While { cond, step, body } => {
            check_cpp_expr_structs_visible(cond, vis_structs)?;
            if let Some(st) = step {
                check_cpp_stmt_structs_visible(st, vis_structs)?;
            }
            check_cpp_stmt_structs_visible(body, vis_structs)
        }
    }
}

fn cpp_expr_uses_var(expr: &MirExpr, target: &str) -> bool {
    match expr {
        MirExpr::Var(v) => v == target,
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => false,
        MirExpr::Unary { expr: inner, .. }
        | MirExpr::ArrayLen { array: inner }
        | MirExpr::StrLen { str_expr: inner }
        | MirExpr::RecordGet { record: inner, .. } => cpp_expr_uses_var(inner, target),
        MirExpr::Binary { lhs, rhs, .. }
        | MirExpr::ArrayGet {
            array: lhs,
            index: rhs,
            ..
        } => cpp_expr_uses_var(lhs, target) || cpp_expr_uses_var(rhs, target),
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            cpp_expr_uses_var(cond, target)
                || cpp_expr_uses_var(then_e, target)
                || cpp_expr_uses_var(else_e, target)
        }
        MirExpr::Call { args, .. } | MirExpr::AllocArray { elems: args, .. } => {
            args.iter().any(|a| cpp_expr_uses_var(a, target))
        }
        MirExpr::MakeClosure { captures, .. }
        | MirExpr::AllocRecord {
            fields: captures, ..
        } => captures.iter().any(|(_, ce)| cpp_expr_uses_var(ce, target)),
        MirExpr::CallClosure { closure, args, .. } => {
            cpp_expr_uses_var(closure, target) || args.iter().any(|a| cpp_expr_uses_var(a, target))
        }
    }
}

pub(crate) fn cpp_stmt_uses_var(stmt: &MirStmt, target: &str) -> bool {
    match stmt {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => false,
        MirStmt::Let { init, .. } => cpp_expr_uses_var(init, target),
        MirStmt::Assign { value, .. } => cpp_expr_uses_var(value, target),
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            cpp_expr_uses_var(array, target)
                || cpp_expr_uses_var(index, target)
                || cpp_expr_uses_var(value, target)
        }
        MirStmt::ArrayPush { array, value } => {
            cpp_expr_uses_var(array, target) || cpp_expr_uses_var(value, target)
        }
        MirStmt::RecordSet { record, value, .. } => {
            cpp_expr_uses_var(record, target) || cpp_expr_uses_var(value, target)
        }
        MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
            cpp_expr_uses_var(expr, target)
        }
        MirStmt::Seq(a, b) => cpp_stmt_uses_var(a, target) || cpp_stmt_uses_var(b, target),
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            cpp_expr_uses_var(cond, target)
                || cpp_stmt_uses_var(then_s, target)
                || cpp_stmt_uses_var(else_s, target)
        }
        MirStmt::While { cond, step, body } => {
            cpp_expr_uses_var(cond, target)
                || step
                    .as_deref()
                    .is_some_and(|st| cpp_stmt_uses_var(st, target))
                || cpp_stmt_uses_var(body, target)
        }
    }
}

fn stmt_has_host_print(s: &MirStmt) -> bool {
    match s {
        MirStmt::Print { .. } => true,
        MirStmt::Seq(a, b) => stmt_has_host_print(a) || stmt_has_host_print(b),
        MirStmt::If { then_s, else_s, .. } => {
            stmt_has_host_print(then_s) || stmt_has_host_print(else_s)
        }
        MirStmt::While { step, body, .. } => {
            step.as_deref().is_some_and(stmt_has_host_print) || stmt_has_host_print(body)
        }
        _ => false,
    }
}

fn strip_cpp_synthetic_fn_trailer<'a>(body_src: &'a str, ret_ty: &MirType) -> &'a str {
    let expected_stmt = match ret_ty {
        MirType::Num => "return 0.0;",
        MirType::Bool => "return false;",
        MirType::Str => "return std::string();",
        MirType::Unit => return body_src,
        _ => "return {};",
    };
    let trimmed_end = body_src.trim_end();
    if let Some(nl_pos) = trimmed_end.rfind('\n') {
        if trimmed_end[nl_pos + 1..].trim() == expected_stmt {
            return &trimmed_end[..nl_pos + 1];
        }
    } else if trimmed_end.trim() == expected_stmt {
        return "";
    }
    body_src
}

fn strip_cs_synthetic_fn_trailer<'a>(body_src: &'a str, ret_ty: &MirType) -> &'a str {
    let expected_stmt = match ret_ty {
        MirType::Num => "return 0.0;",
        MirType::Bool => "return false;",
        MirType::Str => "return \"\";",
        MirType::Unit => return body_src,
        _ => "return default!;",
    };
    let trimmed_end = body_src.trim_end();
    if let Some(nl_pos) = trimmed_end.rfind('\n') {
        if trimmed_end[nl_pos + 1..].trim() == expected_stmt {
            return &trimmed_end[..nl_pos + 1];
        }
    } else if trimmed_end.trim() == expected_stmt {
        return "";
    }
    body_src
}

fn split_record_member_items(inner: &str) -> Vec<String> {
    let bytes = inner.as_bytes();
    let mut items = Vec::new();
    let mut pdepth = 0usize;
    let mut bdepth = 0usize;
    let mut start = 0usize;
    for (idx, &ch) in bytes.iter().enumerate() {
        match ch {
            b'(' => pdepth += 1,
            b')' => pdepth = pdepth.saturating_sub(1),
            b'{' => bdepth += 1,
            b'}' => {
                bdepth = bdepth.saturating_sub(1);
                if pdepth == 0 && bdepth == 0 {
                    let seg = inner[start..=idx].trim();
                    if !seg.is_empty() {
                        items.push(seg.to_string());
                    }
                    start = idx + 1;
                }
            }
            b';' if pdepth == 0 && bdepth == 0 => {
                let seg = inner[start..=idx].trim();
                if !seg.is_empty() {
                    items.push(seg.to_string());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        items.push(tail.to_string());
    }
    items
}

fn expected_cpp_type_str(ty: &MirType) -> String {
    match ty {
        MirType::Num => "double".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Str => "std::string".to_string(),
        MirType::Unit => "void".to_string(),
        MirType::Array(elem) => format!(
            "std::shared_ptr<std::vector<{}>>",
            expected_cpp_type_str(elem)
        ),
        MirType::Record(name) => {
            format!("std::shared_ptr<Rec_{}>", independent_sanitize_ident(name))
        }
        MirType::Closure { params, ret } => {
            let ps: Vec<String> = params.iter().map(expected_cpp_type_str).collect();
            format!(
                "std::function<{}({})>",
                expected_cpp_type_str(ret),
                ps.join(", ")
            )
        }
    }
}

fn expected_cs_type_str(ty: &MirType) -> String {
    match ty {
        MirType::Num => "double".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Str => "string".to_string(),
        MirType::Unit => "void".to_string(),
        MirType::Array(elem) => format!("List<{}>", expected_cs_type_str(elem)),
        MirType::Record(name) => format!("Rec_{}", independent_sanitize_ident(name)),
        MirType::Closure { params, ret } => {
            let mut ps: Vec<String> = params.iter().map(expected_cs_type_str).collect();
            if **ret == MirType::Unit {
                if ps.is_empty() {
                    "Action".to_string()
                } else {
                    format!("Action<{}>", ps.join(", "))
                }
            } else {
                ps.push(expected_cs_type_str(ret));
                format!("Func<{}>", ps.join(", "))
            }
        }
    }
}

fn parse_cpp_type(s: &str) -> Result<MirType, String> {
    let t = s.trim();
    match t {
        "double" => Ok(MirType::Num),
        "bool" => Ok(MirType::Bool),
        "std::string" => Ok(MirType::Str),
        "void" => Ok(MirType::Unit),
        _ => {
            if let Some(inner) = t
                .strip_prefix("std::shared_ptr<std::vector<")
                .and_then(|r| r.strip_suffix(">>"))
            {
                let elem_ty = parse_cpp_type(inner)?;
                validate_mir_value_type(&elem_ty)?;
                return Ok(MirType::Array(Box::new(elem_ty)));
            }
            if let Some(rname) = t
                .strip_prefix("std::shared_ptr<Rec_")
                .and_then(|r| r.strip_suffix('>'))
            {
                return Ok(MirType::Record(unsanitize_ident(rname)?));
            }
            if let Some(inner) = t
                .strip_prefix("std::function<")
                .and_then(|r| r.strip_suffix('>'))
            {
                // Find '(' at angle-bracket depth 0 so higher-order `std::function<R(std::function<A(B)>)>` parses!
                let mut angle_d = 0i32;
                let mut open_p_opt = None;
                for (idx, b) in inner.bytes().enumerate() {
                    match b {
                        b'<' => angle_d += 1,
                        b'>' if angle_d > 0 => angle_d -= 1,
                        b'(' if angle_d == 0 => {
                            open_p_opt = Some(idx);
                            break;
                        }
                        _ => {}
                    }
                }
                let open_p =
                    open_p_opt.ok_or_else(|| format!("Malformed C++ std::function type '{t}'"))?;
                if !inner.ends_with(')') {
                    return Err(format!("Malformed C++ std::function params '{t}'"));
                }
                let ret_s = &inner[..open_p];
                let params_s = &inner[open_p + 1..inner.len() - 1];
                let ret_ty = parse_cpp_type(ret_s)?;
                let mut p_tys = Vec::new();
                for p in split_top_level_type_list(params_s) {
                    let pty = parse_cpp_type(p)?;
                    validate_mir_value_type(&pty)?;
                    p_tys.push(pty);
                }
                if p_tys.len() > 16 {
                    return Err(format!(
                        "CppClosureArityExceeds16 in '{t}': {} parameters exceeds verified 16-parameter target limit",
                        p_tys.len()
                    ));
                }
                return Ok(MirType::Closure {
                    params: p_tys,
                    ret: Box::new(ret_ty),
                });
            }
            Err(format!("Unrecognized C++20 MIR type '{t}'"))
        }
    }
}

fn split_type_and_name(decl: &str) -> Result<(&str, &str), String> {
    let d = decl.trim();
    let bytes = d.as_bytes();
    let mut i = bytes.len();
    while i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') {
        i -= 1;
    }
    if i == 0 || i == bytes.len() {
        return Err(format!("Cannot split type and name in '{d}'"));
    }
    Ok((d[..i].trim(), d[i..].trim()))
}

type RawDecompFn = (String, Vec<(String, MirType)>, MirType, String);

/// Decompile freestanding C++20 emitted by `emit_cpp_program` directly back into `MirProgram`.
pub fn parse_emitted_cpp_to_mir(cpp_src: &str) -> Result<MirProgram, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;
    let footer_pos = find_line_anchored_footer_positions_for_lang(cpp_src, SourceLang::Cpp20);
    let live = match footer_pos.first() {
        Some(&idx) => &cpp_src[..idx],
        None => cpp_src,
    };
    let rest = live
        .strip_prefix(CPP_RUNTIME_PRELUDE)
        .ok_or_else(|| "CppDecompileError: runtime prelude mismatch or tampered".to_string())?;

    let main_idx = rest
        .rfind("int main() {")
        .ok_or_else(|| "CppDecompileError: missing 'int main() {'".to_string())?;
    let expected_main_tail = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
    let actual_main_lines: Vec<&str> = rest[main_idx..]
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let expected_main_lines: Vec<&str> = expected_main_tail
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if actual_main_lines != expected_main_lines {
        return Err("CppDecompileError: tampered 'int main()' epilogue".to_string());
    }

    let body_section = &rest[..main_idx];
    let mut records = Vec::new();
    let mut record_map = HashMap::new();
    let mut forward_declared_structs: BTreeSet<String> = BTreeSet::new();
    let mut vis_struct_names: BTreeSet<String> = BTreeSet::new();
    let mut proto_sigs: HashMap<String, (Vec<MirType>, MirType)> = HashMap::new();
    let mut defined_fns: BTreeSet<String> = BTreeSet::new();
    let mut fn_param_types: HashMap<String, Vec<MirType>> = HashMap::new();
    let mut fn_ret_types = HashMap::new();
    #[allow(clippy::type_complexity)]
    let mut raw_fn_defs: Vec<(
        String,
        Vec<(String, MirType)>,
        Vec<bool>,
        MirType,
        String,
        BTreeSet<String>,
        HashMap<String, Vec<(String, MirType)>>,
        HashMap<String, Vec<MirType>>,
        HashMap<String, MirType>,
    )> = Vec::new();

    let mut pos = 0usize;
    let bytes = body_section.as_bytes();
    while pos < bytes.len() {
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos >= bytes.len() {
            break;
        }
        let rem = &body_section[pos..];
        if let Some(after_struct) = rem.strip_prefix("struct Rec_") {
            let semi_pos = after_struct.find(';');
            let brace_pos = after_struct.find('{');
            match (semi_pos, brace_pos) {
                (Some(sp), Some(bp)) if sp < bp => {
                    // Forward struct declaration `struct Rec_Foo;`
                    let fwd_san = after_struct[..sp].trim();
                    let rn = unsanitize_ident(fwd_san)?;
                    forward_declared_structs.insert(rn.clone());
                    vis_struct_names.insert(rn);
                    pos += "struct Rec_".len() + sp + 1;
                }
                (_, Some(bp)) => {
                    let sname = after_struct[..bp].trim();
                    let rec_name = unsanitize_ident(sname)?;
                    let mut struct_scope_vis = vis_struct_names.clone();
                    struct_scope_vis.insert(rec_name.clone());
                    let abs_open = pos + "struct Rec_".len() + bp;
                    let abs_close = find_matching_delim(body_section, abs_open, b'{', b'}')?;
                    let struct_inner = &body_section[abs_open + 1..abs_close];
                    let mut fields = Vec::new();
                    let mut ctor_lines = Vec::new();
                    for item in split_record_member_items(struct_inner) {
                        let lt = item.as_str();
                        if lt.is_empty() {
                            continue;
                        }
                        if lt.starts_with("explicit Rec_")
                            || lt.starts_with(&format!("Rec_{sname}("))
                        {
                            ctor_lines.push(lt.to_string());
                            continue;
                        }
                        let Some(decl_no_semi) = lt.strip_suffix(';') else {
                            return Err(format!(
                                "Unexpected line inside struct Rec_{sname}: '{lt}'"
                            ));
                        };
                        let (ty_s, fld_sym) = split_type_and_name(decl_no_semi)?;
                        let f_raw = fld_sym
                            .strip_prefix("f_")
                            .ok_or_else(|| format!("Expected f_ field in '{lt}'"))?;
                        let f_ty = parse_cpp_type(ty_s)?;
                        check_cpp_mir_type_structs_visible(&f_ty, &struct_scope_vis)?;
                        fields.push((unsanitize_ident(f_raw)?, f_ty));
                    }
                    // Verify exact canonical constructor line in `struct Rec_<sname>`
                    if ctor_lines.len() != 1 {
                        return Err(format!(
                            "MissingOrDuplicateCppStructCtor in Rec_{sname}: got {} constructor lines",
                            ctor_lines.len()
                        ));
                    }
                    let cl = &ctor_lines[0];
                    if fields.is_empty() {
                        let exp_default = format!("Rec_{sname}() = default;");
                        if cl != &exp_default {
                            return Err(format!(
                                "NonCanonicalCppEmptyStructCtor in Rec_{sname}: '{cl}'"
                            ));
                        }
                    } else {
                        let expected_params: Vec<String> = fields
                            .iter()
                            .map(|(fnm, fty)| {
                                format!(
                                    "{} p_{}",
                                    expected_cpp_type_str(fty),
                                    independent_sanitize_ident(fnm)
                                )
                            })
                            .collect();
                        let expected_inits: Vec<String> = fields
                            .iter()
                            .map(|(fnm, _)| {
                                let fs = independent_sanitize_ident(fnm);
                                format!("f_{fs}(std::move(p_{fs}))")
                            })
                            .collect();
                        let expected_ctor = format!(
                            "explicit Rec_{sname}({}) : {} {{}}",
                            expected_params.join(", "),
                            expected_inits.join(", ")
                        );
                        if cl != &expected_ctor {
                            return Err(format!(
                                "TamperedCppStructCtor in Rec_{sname}: got '{cl}', expected '{expected_ctor}'"
                            ));
                        }
                    }
                    let mut seen_f = BTreeSet::new();
                    for (fnm, _) in &fields {
                        if !seen_f.insert(fnm.clone()) {
                            return Err(format!("DuplicateCppRecordField '{fnm}' in Rec_{sname}"));
                        }
                    }
                    if record_map
                        .insert(rec_name.clone(), fields.clone())
                        .is_some()
                    {
                        return Err(format!("DuplicateCppRecordStructForbidden: '{rec_name}'"));
                    }
                    vis_struct_names.insert(rec_name.clone());
                    records.push(RecordDef {
                        name: rec_name,
                        fields,
                    });
                    pos = abs_close + 1;
                    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                        pos += 1;
                    }
                    if pos >= bytes.len() || bytes[pos] != b';' {
                        return Err("MissingSemicolonAfterCppStruct".to_string());
                    }
                    pos += 1;
                }
                (Some(sp), None) => {
                    let fwd_san = after_struct[..sp].trim();
                    let rn = unsanitize_ident(fwd_san)?;
                    forward_declared_structs.insert(rn.clone());
                    vis_struct_names.insert(rn);
                    pos += "struct Rec_".len() + sp + 1;
                }
                _ => return Err("Malformed C++ struct declaration".to_string()),
            }
            continue;
        }

        // Otherwise function prototype or function definition `<ret_ty> fn_<name>(<params>) ; | { ... }`
        let fn_marker = rem.find(" fn_").ok_or_else(|| {
            format!(
                "Unexpected top-level C++ item near '{}'",
                prefix_preview(rem, 60)
            )
        })?;
        let ret_ty = parse_cpp_type(&rem[..fn_marker])?;
        check_cpp_mir_type_structs_visible(&ret_ty, &vis_struct_names)?;
        let after_fn_prefix = &rem[fn_marker + 4..];
        let open_p_rel = after_fn_prefix
            .find('(')
            .ok_or_else(|| "Missing '(' in C++ function header".to_string())?;
        let fn_sanitized = after_fn_prefix[..open_p_rel].trim();
        let fn_name = unsanitize_ident(fn_sanitized)?;
        let abs_open_p = pos + fn_marker + 4 + open_p_rel;
        let abs_close_p = find_matching_delim(body_section, abs_open_p, b'(', b')')?;
        let params_str = &body_section[abs_open_p + 1..abs_close_p];

        let mut params = Vec::new();
        let mut param_maybe_unused = Vec::new();
        for p_item in split_top_level_type_list(params_str) {
            let p_trim = p_item.trim();
            let (had_mu, p_clean) = match p_trim.strip_prefix("[[maybe_unused]]") {
                Some(r) => (true, r.trim()),
                None => (false, p_trim),
            };
            let (pty_s, p_sym) = split_type_and_name(p_clean)?;
            let p_raw = p_sym
                .strip_prefix("v_")
                .ok_or_else(|| format!("Expected v_ param in '{p_item}'"))?;
            let p_ty = parse_cpp_type(pty_s)?;
            check_cpp_mir_type_structs_visible(&p_ty, &vis_struct_names)?;
            params.push((unsanitize_ident(p_raw)?, p_ty));
            param_maybe_unused.push(had_mu);
        }
        let max_cpp_fn_params = if params.first().map(|(n, _)| n.as_str()) == Some("__env") {
            17
        } else {
            16
        };
        if params.len() > max_cpp_fn_params {
            return Err(format!(
                "CppFunctionArityExceeds16 on '{fn_name}': {} parameters exceeds verified target limit",
                params.len()
            ));
        }

        let mut after_sig = abs_close_p + 1;
        while after_sig < bytes.len() && bytes[after_sig].is_ascii_whitespace() {
            after_sig += 1;
        }
        let param_tys: Vec<MirType> = params.iter().map(|(_, pt)| pt.clone()).collect();
        if after_sig < bytes.len() && bytes[after_sig] == b';' {
            if let Some((prev_ps, prev_ret)) = proto_sigs.get(&fn_name) {
                if prev_ps != &param_tys || prev_ret != &ret_ty {
                    return Err(format!(
                        "ConflictingCppFunctionPrototype on '{fn_name}': ({prev_ps:?}) -> {prev_ret:?} vs ({param_tys:?}) -> {ret_ty:?}"
                    ));
                }
            }
            if defined_fns.contains(&fn_name)
                && (fn_param_types.get(&fn_name) != Some(&param_tys)
                    || fn_ret_types.get(&fn_name) != Some(&ret_ty))
            {
                return Err(format!("ConflictingCppPrototypeAfterDef on '{fn_name}'"));
            }
            proto_sigs.insert(fn_name.clone(), (param_tys.clone(), ret_ty.clone()));
            fn_param_types.insert(fn_name.clone(), param_tys);
            fn_ret_types.insert(fn_name, ret_ty);
            pos = after_sig + 1;
        } else if after_sig < bytes.len() && bytes[after_sig] == b'{' {
            if !defined_fns.insert(fn_name.clone()) {
                return Err(format!("DuplicateCppFunctionDefForbidden: '{fn_name}'"));
            }
            if let Some((proto_ps, proto_ret)) = proto_sigs.get(&fn_name) {
                if proto_ret != &ret_ty {
                    return Err(format!(
                        "CppPrototypeReturnTypeMismatch on '{fn_name}': {proto_ret:?} vs {ret_ty:?}"
                    ));
                }
                if proto_ps != &param_tys {
                    return Err(format!(
                        "CppPrototypeParamTypeMismatch on '{fn_name}': {proto_ps:?} vs {param_tys:?}"
                    ));
                }
            }
            let abs_close_b = find_matching_delim(body_section, after_sig, b'{', b'}')?;
            let fn_body_str = body_section[after_sig + 1..abs_close_b].to_string();
            fn_param_types.insert(fn_name.clone(), param_tys);
            fn_ret_types.insert(fn_name.clone(), ret_ty.clone());
            raw_fn_defs.push((
                fn_name,
                params,
                param_maybe_unused,
                ret_ty,
                fn_body_str,
                vis_struct_names.clone(),
                record_map.clone(),
                fn_param_types.clone(),
                fn_ret_types.clone(),
            ));
            pos = abs_close_b + 1;
        } else {
            return Err(format!(
                "Unexpected token after C++ signature of '{fn_name}'"
            ));
        }
    }

    for fwd_rec in &forward_declared_structs {
        if !record_map.contains_key(fwd_rec) {
            return Err(format!(
                "UndefinedCppForwardDeclaredStructForbidden: forward-declared 'Rec_{}' has no struct definition",
                independent_sanitize_ident(fwd_rec)
            ));
        }
    }
    for proto_fn in proto_sigs.keys() {
        if !defined_fns.contains(proto_fn) {
            return Err(format!(
                "UndefinedCppFunctionPrototypeForbidden: prototype 'fn_{}' has no definition",
                independent_sanitize_ident(proto_fn)
            ));
        }
    }
    if !defined_fns.contains("main") {
        return Err("MissingCppEntryFnMainDefinition".to_string());
    }

    let mut functions = Vec::with_capacity(raw_fn_defs.len());
    for (
        name,
        params,
        param_maybe_unused,
        ret_ty,
        body_src,
        lex_vis_structs,
        lex_records,
        lex_fn_params,
        lex_fn_rets,
    ) in raw_fn_defs
    {
        if name == "main" && (!params.is_empty() || ret_ty != MirType::Num) {
            return Err("InvalidCppEntryFnMainSignature".to_string());
        }
        let mut ctx = TargetDecompCtx::new(
            lex_records.clone(),
            lex_fn_params.clone(),
            lex_fn_rets.clone(),
            ret_ty.clone(),
            &params,
        )?;
        let trimmed_body = strip_cpp_synthetic_fn_trailer(&body_src, &ret_ty);
        let was_stripped = trimmed_body.len() < body_src.len();
        let stmts = parse_cpp_stmt_block(trimmed_body, &mut ctx)?;
        let mut seq = seq_from_vec(stmts);
        if ret_ty != MirType::Unit && !js_mir_stmt_definitely_returns(&seq) {
            if was_stripped && matches!(ret_ty, MirType::Num | MirType::Bool | MirType::Str) {
                let mut ctx_full = TargetDecompCtx::new(
                    lex_records,
                    lex_fn_params,
                    lex_fn_rets,
                    ret_ty.clone(),
                    &params,
                )?;
                seq = seq_from_vec(parse_cpp_stmt_block(&body_src, &mut ctx_full)?);
            }
            if !js_mir_stmt_definitely_returns(&seq) {
                return Err(format!(
                    "CppNullOrMissingReturnFallthrough in '{name}': non-void C++20 function does not return on all control-flow paths"
                ));
            }
        }
        check_cpp_stmt_structs_visible(&seq, &lex_vis_structs)?;
        for ((pname, _), &had_mu) in params.iter().zip(param_maybe_unused.iter()) {
            if !had_mu && !cpp_stmt_uses_var(&seq, pname) {
                return Err(format!(
                    "CppUnusedParamWithoutMaybeUnusedForbidden (-Werror,-Wunused-parameter): parameter 'v_{}' in 'fn_{}' is unused without [[maybe_unused]]",
                    independent_sanitize_ident(pname),
                    independent_sanitize_ident(&name)
                ));
            }
        }
        validate_loop_control_enclosed(&seq, 0)?;
        functions.push(MirFunction {
            name,
            params,
            ret_ty,
            body: seq,
        });
    }

    let mut required_axioms = Vec::new();
    if functions.iter().any(|f| stmt_has_host_print(&f.body)) {
        required_axioms.push("host.console.log".to_string());
    }

    Ok(MirProgram {
        records,
        functions,
        required_axioms,
    })
}

fn parse_cpp_stmt_block(src: &str, ctx: &mut TargetDecompCtx) -> Result<Vec<MirStmt>, String> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos >= bytes.len() {
            break;
        }
        let rem = &src[pos..];

        // 1. RecordSet / ArraySet / ArrayPush sequenced blocks
        if rem.starts_with("{ auto r_lhs = ") {
            let close_b = find_matching_delim(src, pos, b'{', b'}')?;
            let inner = src[pos + 1..close_b].trim();
            let st = parse_cpp_record_set_block(inner, ctx)?;
            ctx.validate_simple_stmt_types(&st)?;
            out.push(st);
            pos = close_b + 1;
            continue;
        }
        if rem.starts_with("{ auto a_lhs = ") {
            let close_b = find_matching_delim(src, pos, b'{', b'}')?;
            let inner = src[pos + 1..close_b].trim();
            let st = parse_cpp_array_mut_block(inner, ctx)?;
            ctx.validate_simple_stmt_types(&st)?;
            out.push(st);
            pos = close_b + 1;
            continue;
        }

        // 2. `if (...) { ... } [else { ... }]`
        if rem.starts_with("if (") {
            let open_p = pos + 3;
            let close_p = find_matching_delim(src, open_p, b'(', b')')?;
            let cond_raw = src[open_p + 1..close_p].trim();
            let mut inner_cond = cond_raw;
            if is_enclosed_in_parens(inner_cond) {
                while is_enclosed_in_parens(inner_cond) {
                    inner_cond = inner_cond[1..inner_cond.len() - 1].trim();
                }
                if find_top_level_binop(inner_cond, false)
                    .is_some_and(|(_, op, _)| op == "==" || op == "!=")
                {
                    return Err(format!(
                        "CppExtraneousEqualityParensForbidden in 'if ({cond_raw})': rejected by '-Werror,-Wparentheses-equality'"
                    ));
                }
            }
            let cond_e = parse_cpp_expr(cond_raw, ctx)?;
            if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
                return Err("NonBoolCppIfConditionForbidden".to_string());
            }
            let mut cur = close_p + 1;
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            let close_then = find_matching_delim(src, cur, b'{', b'}')?;
            let mut then_ctx = ctx.enter_child_block();
            let then_stmts = parse_cpp_stmt_block(&src[cur + 1..close_then], &mut then_ctx)?;
            cur = close_then + 1;
            let saved = cur;
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            let else_s = if src[cur..].starts_with("else")
                && src[cur + 4..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace() || c == '{')
            {
                cur += 4;
                while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                    cur += 1;
                }
                let close_else = find_matching_delim(src, cur, b'{', b'}')?;
                let mut else_ctx = ctx.enter_child_block();
                let es = parse_cpp_stmt_block(&src[cur + 1..close_else], &mut else_ctx)?;
                pos = close_else + 1;
                seq_from_vec(es)
            } else {
                pos = saved;
                MirStmt::Skip
            };
            out.push(MirStmt::If {
                cond: cond_e,
                then_s: Box::new(seq_from_vec(then_stmts)),
                else_s: Box::new(else_s),
            });
            continue;
        }

        // 3. `for (; <cond>; <step>) { ... }`
        if rem.starts_with("for (;") {
            let open_p = pos + 4;
            let close_p = find_matching_delim(src, open_p, b'(', b')')?;
            let header_parts = split_top_level_delim(&src[open_p + 1..close_p], b';');
            if header_parts.len() != 3 {
                return Err(format!(
                    "Malformed C++ for header: '{}'",
                    &src[open_p..=close_p]
                ));
            }
            let for_cond_raw = header_parts[1].trim();
            let mut inner_for_cond = for_cond_raw;
            if is_enclosed_in_parens(inner_for_cond) {
                while is_enclosed_in_parens(inner_for_cond) {
                    inner_for_cond = inner_for_cond[1..inner_for_cond.len() - 1].trim();
                }
                if find_top_level_binop(inner_for_cond, false)
                    .is_some_and(|(_, op, _)| op == "==" || op == "!=")
                {
                    return Err(format!(
                        "CppExtraneousEqualityParensForbidden in 'for (; {for_cond_raw}; ...)': rejected by '-Werror,-Wparentheses-equality'"
                    ));
                }
            }
            let cond_e = parse_cpp_expr(for_cond_raw, ctx)?;
            if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
                return Err("NonBoolCppForConditionForbidden".to_string());
            }
            let step_opt = if header_parts[2].is_empty() {
                None
            } else {
                Some(Box::new(parse_cpp_for_step(header_parts[2], ctx)?))
            };
            let mut cur = close_p + 1;
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            let close_body = find_matching_delim(src, cur, b'{', b'}')?;
            let mut body_ctx = ctx.enter_child_block();
            let body_stmts = parse_cpp_stmt_block(&src[cur + 1..close_body], &mut body_ctx)?;
            out.push(MirStmt::While {
                cond: cond_e,
                step: step_opt,
                body: Box::new(seq_from_vec(body_stmts)),
            });
            pos = close_body + 1;
            continue;
        }

        // 4. Simple semicolon-terminated statement
        let semi_rel = find_top_level_semicolon(rem).ok_or_else(|| {
            format!(
                "Missing ';' in C++ statement near '{}'",
                prefix_preview(rem, 60)
            )
        })?;
        let stmt_str = rem[..semi_rel].trim();
        let st = parse_cpp_simple_stmt(stmt_str, ctx)?;
        ctx.validate_simple_stmt_types(&st)?;
        out.push(st);
        pos += semi_rel + 1;
    }
    Ok(out)
}

fn find_top_level_semicolon(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut dp = 0i32;
    let mut db = 0i32;
    let mut dk = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => dp += 1,
            b')' => dp -= 1,
            b'{' => db += 1,
            b'}' => db -= 1,
            b'[' => dk += 1,
            b']' => dk -= 1,
            b';' if dp == 0 && db == 0 && dk == 0 => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

fn parse_cpp_record_set_block(inner: &str, ctx: &mut TargetDecompCtx) -> Result<MirStmt, String> {
    let parts = split_top_level_delim(inner, b';');
    if parts.len() != 4 || !parts[3].is_empty() {
        return Err(format!(
            "Malformed C++ RecordSet block (expected exact 3 ';'-terminated statements): '{inner}'"
        ));
    }
    let rec_s = parts[0]
        .strip_prefix("auto r_lhs =")
        .ok_or_else(|| "Missing 'auto r_lhs ='".to_string())?
        .trim();
    let val_s = parts[1]
        .strip_prefix("auto r_rhs =")
        .ok_or_else(|| "Missing 'auto r_rhs ='".to_string())?
        .trim();
    let assign_s = parts[2].trim();
    let fld_san = assign_s
        .strip_prefix("r_lhs->f_")
        .and_then(|r| r.strip_suffix("= std::move(r_rhs)"))
        .ok_or_else(|| format!("Malformed r_lhs field write: '{assign_s}'"))?
        .trim();
    let field = unsanitize_ident(fld_san)?;
    let rec_e = parse_cpp_expr(rec_s, ctx)?;
    let val_e = parse_cpp_expr(val_s, ctx)?;
    let (record_name, _) = ctx.resolve_record_field(&rec_e, &field)?;
    Ok(MirStmt::RecordSet {
        record: rec_e,
        record_name,
        field,
        value: val_e,
    })
}

fn parse_cpp_array_mut_block(inner: &str, ctx: &mut TargetDecompCtx) -> Result<MirStmt, String> {
    let parts = split_top_level_delim(inner, b';');
    if parts.len() == 4
        && parts[3].is_empty()
        && parts[2].trim() == "a_lhs->push_back(std::move(a_rhs))"
    {
        let arr_s = parts[0]
            .strip_prefix("auto a_lhs =")
            .ok_or_else(|| "Missing 'auto a_lhs =' in ArrayPush block".to_string())?
            .trim();
        let val_s = parts[1]
            .strip_prefix("auto a_rhs =")
            .ok_or_else(|| "Missing 'auto a_rhs =' in ArrayPush block".to_string())?
            .trim();
        return Ok(MirStmt::ArrayPush {
            array: parse_cpp_expr(arr_s, ctx)?,
            value: parse_cpp_expr(val_s, ctx)?,
        });
    }
    if parts.len() == 5
        && parts[4].is_empty()
        && parts[3].trim() == "js_arr_set(std::move(a_lhs), a_idx, std::move(a_rhs))"
    {
        let arr_s = parts[0]
            .strip_prefix("auto a_lhs =")
            .ok_or_else(|| "Missing 'auto a_lhs =' in ArraySet block".to_string())?
            .trim();
        let idx_s = parts[1]
            .strip_prefix("auto a_idx =")
            .ok_or_else(|| "Missing 'auto a_idx =' in ArraySet block".to_string())?
            .trim();
        let val_s = parts[2]
            .strip_prefix("auto a_rhs =")
            .ok_or_else(|| "Missing 'auto a_rhs =' in ArraySet block".to_string())?
            .trim();
        return Ok(MirStmt::ArraySet {
            array: parse_cpp_expr(arr_s, ctx)?,
            index: parse_cpp_expr(idx_s, ctx)?,
            value: parse_cpp_expr(val_s, ctx)?,
        });
    }
    Err(format!("Malformed C++ ArraySet/ArrayPush block: '{inner}'"))
}

fn parse_cpp_for_step(step_s: &str, ctx: &mut TargetDecompCtx) -> Result<MirStmt, String> {
    let t = step_s.trim();
    let step_mir = if let Some(inner) = t
        .strip_prefix("[&]() {")
        .and_then(|r| r.strip_suffix("}()"))
    {
        let inner_t = inner.trim();
        if inner_t.starts_with("auto r_lhs =") {
            let st = parse_cpp_record_set_block(inner_t, ctx)?;
            ctx.validate_simple_stmt_types(&st)?;
            st
        } else if inner_t.starts_with("auto a_lhs =") {
            let st = parse_cpp_array_mut_block(inner_t, ctx)?;
            ctx.validate_simple_stmt_types(&st)?;
            st
        } else {
            let mut step_ctx = ctx.enter_child_block();
            let stmts = parse_cpp_stmt_block(inner_t, &mut step_ctx)?;
            seq_from_vec(stmts)
        }
    } else {
        let st = parse_cpp_simple_stmt(t, ctx)?;
        if matches!(st, MirStmt::Let { .. }) {
            return Err(
                "CppForStepDeclarationForbidden: variable declaration is illegal in C++20 'for (; cond; <step>)' expression clause"
                    .to_string(),
            );
        }
        ctx.validate_simple_stmt_types(&st)?;
        st
    };
    if crate::backend::cpp_emitter::mir_step_has_forbidden_ctrl(&step_mir, false) {
        return Err(
            "StepLambdaControlFlowUnsupported: Return/Break/Continue forbidden inside C++20 for-step"
                .to_string(),
        );
    }
    Ok(step_mir)
}

fn contains_cpp_ident_token(s: &str, target: &str) -> bool {
    let sb = s.as_bytes();
    let tb = target.as_bytes();
    if tb.is_empty() || sb.len() < tb.len() {
        return false;
    }
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut i = 0usize;
    while i < sb.len() {
        if sb[i] == b'"' || sb[i] == b'\'' {
            let q = sb[i];
            i += 1;
            while i < sb.len() {
                if sb[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if sb[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if is_id(sb[i]) {
            let start = i;
            i += 1;
            while i < sb.len() && is_id(sb[i]) {
                i += 1;
            }
            if &sb[start..i] == tb {
                return true;
            }
            continue;
        }
        i += 1;
    }
    false
}

fn parse_cpp_simple_stmt(stmt_s: &str, ctx: &mut TargetDecompCtx) -> Result<MirStmt, String> {
    if stmt_s == "break" {
        return Ok(MirStmt::Break);
    }
    if stmt_s == "continue" {
        return Ok(MirStmt::Continue);
    }
    if stmt_s == "return" {
        return Ok(MirStmt::Return(MirExpr::UnitLit));
    }
    if let Some(ret_e_s) = stmt_s.strip_prefix("return ") {
        let e = parse_cpp_expr(ret_e_s.trim(), ctx)?;
        return Ok(MirStmt::Return(e));
    }
    if let Some(decl_rest) = stmt_s.strip_prefix("[[maybe_unused]] ") {
        let eq_pos = find_top_level_assign_eq(decl_rest)
            .ok_or_else(|| format!("Missing '=' in C++ Let '{stmt_s}'"))?;
        let lhs = decl_rest[..eq_pos].trim();
        let rhs = decl_rest[eq_pos + 1..].trim();
        let (ty_s, v_sym) = split_type_and_name(lhs)?;
        let v_raw = v_sym
            .strip_prefix("v_")
            .ok_or_else(|| format!("Expected v_ local in '{stmt_s}'"))?;
        let raw_name = unsanitize_ident(v_raw)?;
        let ty = parse_cpp_type(ty_s)?;
        if !ctx.cur_block_decls.contains(&raw_name)
            && ctx
                .local_types
                .contains_key(&ctx.resolve_local_name(&raw_name))
            && contains_cpp_ident_token(rhs, v_sym)
        {
            return Err(format!(
                "SelfReferentialShadowedCppInitializerForbidden on '{v_sym}' in '{stmt_s}'"
            ));
        }
        let init = parse_cpp_expr(rhs, ctx)?;
        let init_ty = ctx.infer_expr_type(&init)?;
        if init_ty != ty {
            return Err(format!(
                "CppLetTypeMismatch on '{raw_name}': declared {ty:?}, init has {init_ty:?}"
            ));
        }
        let name = ctx.alloc_cpp_let_name(raw_name)?;
        ctx.local_types.insert(name.clone(), ty.clone());
        return Ok(MirStmt::Let { name, ty, init });
    }
    if let Some(print_inner) = stmt_s
        .strip_prefix("std::cout << ")
        .and_then(|r| r.strip_suffix(" << \"\\n\""))
    {
        let p = print_inner.trim();
        if p.starts_with("js_fmt_num(")
            && find_matching_delim(p, "js_fmt_num".len(), b'(', b')') == Ok(p.len() - 1)
        {
            let num_arg = &p["js_fmt_num(".len()..p.len() - 1];
            let e = parse_cpp_expr(num_arg, ctx)?;
            if ctx.infer_expr_type(&e)? != MirType::Num {
                return Err(format!("Expected MirType::Num in js_fmt_num: '{p}'"));
            }
            return Ok(MirStmt::Print {
                expr: e,
                ty: MirType::Num,
            });
        }
        let bool_sfx = ") ? \"true\" : \"false\")";
        if p.starts_with("((")
            && p.ends_with(bool_sfx)
            && find_matching_delim(p, 0, b'(', b')') == Ok(p.len() - 1)
            && find_matching_delim(p, 1, b'(', b')') == Ok(p.len() - bool_sfx.len())
        {
            let bool_arg = &p[2..p.len() - bool_sfx.len()];
            let e = parse_cpp_expr(bool_arg, ctx)?;
            if ctx.infer_expr_type(&e)? != MirType::Bool {
                return Err(format!("Expected MirType::Bool in C++ bool print: '{p}'"));
            }
            return Ok(MirStmt::Print {
                expr: e,
                ty: MirType::Bool,
            });
        }
        let e = parse_cpp_expr(p, ctx)?;
        let ty = ctx.infer_expr_type(&e)?;
        if ty != MirType::Str {
            return Err(format!(
                "UnformattedCppCoutNonStringForbidden: expected MirType::Str (or js_fmt_num / bool ternary), got {ty:?} in '{stmt_s}'"
            ));
        }
        return Ok(MirStmt::Print { expr: e, ty });
    }
    if stmt_s.starts_with("js_arr_set(")
        && find_matching_delim(stmt_s, "js_arr_set".len(), b'(', b')') == Ok(stmt_s.len() - 1)
    {
        let args_s = &stmt_s["js_arr_set(".len()..stmt_s.len() - 1];
        let args = split_top_level_delim(args_s, b',');
        if args.len() != 3 {
            return Err(format!("Malformed js_arr_set: '{stmt_s}'"));
        }
        let array = parse_cpp_expr(args[0], ctx)?;
        let index = parse_cpp_expr(args[1], ctx)?;
        let value = parse_cpp_expr(args[2], ctx)?;
        if cpp_expr_may_effect_or_trap(&array)
            || cpp_expr_may_effect_or_trap(&index)
            || cpp_expr_may_effect_or_trap(&value)
        {
            return Err(
                "UnsequencedCppArraySetForbidden: side-effecting or trapping C++20 js_arr_set must use canonical '{ auto a_lhs = ...; }' sequencing"
                    .to_string(),
            );
        }
        return Ok(MirStmt::ArraySet {
            array,
            index,
            value,
        });
    }
    if stmt_s.starts_with("(void)(")
        && find_matching_delim(stmt_s, "(void)".len(), b'(', b')') == Ok(stmt_s.len() - 1)
    {
        let void_inner = &stmt_s["(void)(".len()..stmt_s.len() - 1];
        return Ok(MirStmt::ExprStmt(parse_cpp_expr(void_inner, ctx)?));
    }
    // `(<arr>)->push_back(<val>)`
    if stmt_s.starts_with('(') {
        let close_p = find_matching_delim(stmt_s, 0, b'(', b')')?;
        let after = &stmt_s[close_p + 1..];
        if after.starts_with("->push_back(")
            && find_matching_delim(after, "->push_back".len(), b'(', b')') == Ok(after.len() - 1)
        {
            let push_arg = &after["->push_back(".len()..after.len() - 1];
            let array = parse_cpp_expr(&stmt_s[1..close_p], ctx)?;
            let value = parse_cpp_expr(push_arg, ctx)?;
            if cpp_expr_may_effect_or_trap(&array) || cpp_expr_may_effect_or_trap(&value) {
                return Err(
                    "UnsequencedCppArrayPushForbidden: side-effecting or trapping C++20 push_back must use canonical '{ auto a_lhs = ...; }' sequencing"
                        .to_string(),
                );
            }
            return Ok(MirStmt::ArrayPush { array, value });
        }
    }
    if stmt_s.starts_with("v_") {
        if let Some(eq_pos) = find_top_level_assign_eq(stmt_s) {
            let lhs = stmt_s[..eq_pos].trim();
            let rhs = stmt_s[eq_pos + 1..].trim();
            let raw_name = unsanitize_ident(lhs.strip_prefix("v_").unwrap())?;
            let name = ctx.resolve_local_name(&raw_name);
            let Some(exp_ty) = ctx.local_types.get(&name).cloned() else {
                return Err(format!("AssignToUndeclaredCppLocal '{raw_name}'"));
            };
            let canonical_self_cast = format!("static_cast<const decltype({lhs})&>({lhs})");
            let value = if rhs == canonical_self_cast {
                MirExpr::Var(name.clone())
            } else {
                let v = parse_cpp_expr(rhs, ctx)?;
                if matches!(&v, MirExpr::Var(rhs_nm) if rhs_nm == &name) {
                    return Err(format!(
                        "CppUncastSelfAssignForbidden on '{name}': rejected by '-Werror,-Wself-assign'"
                    ));
                }
                v
            };
            let val_ty = ctx.infer_expr_type(&value)?;
            if val_ty != exp_ty {
                return Err(format!(
                    "CppAssignTypeMismatch on '{name}': expected {exp_ty:?}, got {val_ty:?}"
                ));
            }
            return Ok(MirStmt::Assign { name, value });
        }
    }
    Err(format!("Unrecognized C++20 statement: '{stmt_s}'"))
}

fn find_top_level_assign_eq(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut dp = 0i32;
    let mut db = 0i32;
    let mut dk = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => dp += 1,
            b')' => dp -= 1,
            b'{' => db += 1,
            b'}' => db -= 1,
            b'[' => dk += 1,
            b']' => dk -= 1,
            b'=' if dp == 0 && db == 0 && dk == 0 => {
                let prev = if i > 0 { bytes[i - 1] } else { 0 };
                let next = if i + 1 < bytes.len() { bytes[i + 1] } else { 0 };
                if prev != b'='
                    && prev != b'!'
                    && prev != b'<'
                    && prev != b'>'
                    && next != b'='
                    && next != b'>'
                {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn cpp_expr_may_effect_or_trap(expr: &MirExpr) -> bool {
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
        | MirExpr::RecordGet { record: inner, .. } => cpp_expr_may_effect_or_trap(inner),
        MirExpr::Binary { lhs, rhs, .. } => {
            cpp_expr_may_effect_or_trap(lhs) || cpp_expr_may_effect_or_trap(rhs)
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            cpp_expr_may_effect_or_trap(cond)
                || cpp_expr_may_effect_or_trap(then_e)
                || cpp_expr_may_effect_or_trap(else_e)
        }
        MirExpr::MakeClosure { captures, .. } => captures
            .iter()
            .any(|(_, ce)| cpp_expr_may_effect_or_trap(ce)),
        MirExpr::AllocArray { elems, .. } => elems.iter().any(cpp_expr_may_effect_or_trap),
        MirExpr::AllocRecord { fields, .. } => {
            fields.iter().any(|(_, fe)| cpp_expr_may_effect_or_trap(fe))
        }
    }
}

fn is_cpp_seq_temp_str(raw: &str, ctx: &TargetDecompCtx) -> bool {
    let mut t = raw.trim();
    while is_enclosed_in_parens(t) {
        t = t[1..t.len() - 1].trim();
    }
    ctx.seq_temp_exprs.contains_key(t)
}

fn try_unwrap_cpp_self_cast(s_raw: &str) -> Option<&str> {
    let mut s = s_raw.trim();
    if is_enclosed_in_parens(s) {
        s = s[1..s.len() - 1].trim();
    }
    if s.starts_with("static_cast<const decltype(") && s.ends_with(')') {
        let dt_open = "static_cast<const decltype".len();
        if let Ok(dt_close) = find_matching_delim(s, dt_open, b'(', b')') {
            let inner1 = s[dt_open + 1..dt_close].trim();
            if let Some(after_cast) = s[dt_close + 1..s.len() - 1].strip_prefix("&>(") {
                let inner2 = after_cast.trim();
                // `[R33-B-HIGH-02]`: Reject outer-parenthesized lvalues `decltype((...))` (`bool&`),
                // which fail under `clang++ -Werror,-Wignored-reference-qualifiers`!
                if !is_enclosed_in_parens(inner1) && inner1 == inner2 {
                    return Some(inner1);
                }
            }
        }
    }
    None
}

fn try_unwrap_cs_jsrt_id(s_raw: &str) -> Option<&str> {
    let mut s = s_raw.trim();
    if is_enclosed_in_parens(s) {
        s = s[1..s.len() - 1].trim();
    }
    if s.starts_with("JsRt.Id(")
        && find_matching_delim(s, "JsRt.Id".len(), b'(', b')') == Ok(s.len() - 1)
    {
        return Some(s["JsRt.Id(".len()..s.len() - 1].trim());
    }
    None
}

fn parse_cpp_expr(expr_s: &str, ctx: &TargetDecompCtx) -> Result<MirExpr, String> {
    let s = expr_s.trim();
    if let Some(bound_e) = ctx.seq_temp_exprs.get(s) {
        return Ok(bound_e.clone());
    }
    if s.starts_with("[&]() { auto s_")
        && s.ends_with("}()")
        && find_matching_delim(s, "[&]() ".len(), b'{', b'}') == Ok(s.len() - 3)
    {
        let seq_inner = &s["[&]() {".len()..s.len() - 3];
        let stmts = split_top_level_delim(seq_inner.trim(), b';');
        if stmts.len() >= 4 && stmts.last().is_some_and(|last| last.is_empty()) {
            let k = stmts.len() - 2;
            let mut sub_ctx = ctx.clone();
            let mut depth_tag: Option<String> = None;
            let mut expected_temps = Vec::with_capacity(k);
            for (idx, bind_s) in stmts[..k].iter().enumerate() {
                let rest = bind_s
                    .trim()
                    .strip_prefix("auto ")
                    .ok_or_else(|| format!("Malformed C++ seq binding '{bind_s}'"))?;
                let eq_pos = find_top_level_assign_eq(rest)
                    .ok_or_else(|| format!("Missing '=' in C++ seq binding '{bind_s}'"))?;
                let tname = rest[..eq_pos].trim();
                if idx == 0 {
                    let d = tname
                        .strip_prefix("s_")
                        .and_then(|r| r.strip_suffix("_0"))
                        .filter(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
                        .ok_or_else(|| format!("Malformed C++ seq temp_0 '{tname}'"))?;
                    depth_tag = Some(d.to_string());
                }
                let want_nm = format!("s_{}_{idx}", depth_tag.as_deref().unwrap());
                if tname != want_nm || ctx.seq_temp_exprs.contains_key(tname) {
                    return Err(format!(
                        "OutOfOrderOrDuplicateCppSeqTemp: got '{tname}', expected fresh '{want_nm}'"
                    ));
                }
                let rhs_e = parse_cpp_expr(rest[eq_pos + 1..].trim(), ctx)?;
                sub_ctx.seq_temp_exprs.insert(want_nm.clone(), rhs_e);
                expected_temps.push(want_nm);
            }
            let ret_t = stmts[k]
                .trim()
                .strip_prefix("return ")
                .ok_or_else(|| format!("Missing return in C++ seq expr '{s}'"))?
                .trim();
            let is_canonical_ret = {
                let mut ok = false;
                if k == 2 {
                    let t0 = &expected_temps[0];
                    let t1 = &expected_temps[1];
                    for bop_sym in ["+", "-", "*", "/", "==", "!=", "<", "<=", ">", ">="] {
                        if ret_t == format!("(({t0}) {bop_sym} ({t1}))") {
                            ok = true;
                            break;
                        }
                    }
                    if !ok {
                        let two_args = format!("({t0}, {t1})");
                        for h in [
                            "js_str_concat",
                            "std::fmod",
                            "js_bit_and",
                            "js_bit_or",
                            "js_bit_xor",
                            "js_shl",
                            "js_shr_s",
                            "js_shr_u",
                        ] {
                            if ret_t == format!("{h}{two_args}") {
                                ok = true;
                                break;
                            }
                        }
                        if !ok && ret_t.starts_with("js_arr_get<") {
                            if let Ok(ca) =
                                find_matching_delim(ret_t, "js_arr_get".len(), b'<', b'>')
                            {
                                if ret_t[ca + 1..] == two_args {
                                    ok = true;
                                }
                            }
                        }
                    }
                }
                if !ok {
                    if let Some(after_fn) = ret_t.strip_prefix("fn_") {
                        if let Some(op_p) = after_fn.find('(') {
                            let fn_id = &after_fn[..op_p];
                            if !fn_id.is_empty()
                                && fn_id
                                    .bytes()
                                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                                && after_fn[op_p..] == format!("({})", expected_temps.join(", "))
                            {
                                ok = true;
                            }
                        }
                    }
                }
                if !ok
                    && ret_t
                        == format!(
                            "({})({})",
                            expected_temps[0],
                            expected_temps[1..].join(", ")
                        )
                {
                    ok = true;
                }
                ok
            };
            if !is_canonical_ret {
                return Err(format!(
                    "NonCanonicalCppSeqExprReturn (must use linear left-to-right s_d_0..s_d_(k-1)): '{ret_t}'"
                ));
            }
            return parse_cpp_expr(ret_t, &sub_ctx);
        }
        return Err(format!("Malformed C++ sequenced expression '{s}'"));
    }
    if s == "true" {
        return Ok(MirExpr::BoolLit(true));
    }
    if s == "false" {
        return Ok(MirExpr::BoolLit(false));
    }
    if s == "void()" {
        return Ok(MirExpr::UnitLit);
    }
    if s == "std::numeric_limits<double>::quiet_NaN()" {
        return Ok(MirExpr::NumLit(f64::NAN));
    }
    if s == "std::numeric_limits<double>::infinity()" {
        return Ok(MirExpr::NumLit(f64::INFINITY));
    }
    if s == "(-std::numeric_limits<double>::infinity())" {
        return Ok(MirExpr::NumLit(f64::NEG_INFINITY));
    }
    if s == "(-0.0)" {
        return Ok(MirExpr::NumLit(-0.0));
    }
    if s.starts_with("std::string(")
        && find_matching_delim(s, "std::string".len(), b'(', b')') == Ok(s.len() - 1)
    {
        let inner_str = &s["std::string(".len()..s.len() - 1];
        if inner_str.trim().is_empty() {
            return Ok(MirExpr::StrLit(String::new()));
        }
        let parts = split_top_level_delim(inner_str, b',');
        if parts.is_empty() {
            return Ok(MirExpr::StrLit(String::new()));
        }
        let raw_bytes = unescape_cpp_str_raw_bytes(parts[0])?;
        match parts.len() {
            1 => {
                if raw_bytes.contains(&0) {
                    return Err(
                        "InvalidNullTerminatedCppStringWithEmbeddedNul: 1-arg std::string truncates at NUL; use std::string(lit, len)"
                            .to_string(),
                    );
                }
                let decoded = String::from_utf8(raw_bytes)
                    .map_err(|_| "InvalidUtf8InCppStringLiteral".to_string())?;
                return Ok(MirExpr::StrLit(decoded));
            }
            2 => {
                let len_tok = parts[1].trim();
                if len_tok.is_empty()
                    || !len_tok.bytes().all(|b| b.is_ascii_digit())
                    || (len_tok.len() > 1 && len_tok.starts_with('0'))
                {
                    return Err(format!(
                        "NonCanonicalCppStringLengthExpr: expected canonical base-10 byte length without leading zeros or suffixes, got '{}'",
                        parts[1]
                    ));
                }
                let explicit_len = len_tok
                    .parse::<usize>()
                    .map_err(|_| format!("InvalidCppStringLength: '{}'", parts[1]))?;
                if explicit_len > raw_bytes.len() {
                    return Err(format!(
                        "CppStringLengthOutOfBounds: explicit len {explicit_len} exceeds literal byte len {}",
                        raw_bytes.len()
                    ));
                }
                let decoded =
                    String::from_utf8(raw_bytes[..explicit_len].to_vec()).map_err(|_| {
                        "CppStringLengthSplitsOrCorruptsUtf8: slice is not valid UTF-8".to_string()
                    })?;
                return Ok(MirExpr::StrLit(decoded));
            }
            _ => return Err(format!("Unsupported std::string(...) arity in '{s}'")),
        }
    }
    if s.starts_with("static_cast<const decltype(") {
        return Err(format!(
            "NonCanonicalCppSelfCastPositionForbidden: 'static_cast<const decltype(...)&>(...)' is only valid on self-assignment or self-comparison RHS, got '{s}'"
        ));
    }
    if s.starts_with("static_cast<double>((")
        && s.ends_with(")->size())")
        && find_matching_delim(s, "static_cast<double>".len(), b'(', b')') == Ok(s.len() - 1)
        && find_matching_delim(s, "static_cast<double>(".len(), b'(', b')')
            == Ok(s.len() - ")->size())".len())
    {
        let arr_inner = &s["static_cast<double>((".len()..s.len() - ")->size())".len()];
        return Ok(MirExpr::ArrayLen {
            array: Box::new(parse_cpp_expr(arr_inner, ctx)?),
        });
    }
    if s.starts_with("js_str_utf16_len(")
        && find_matching_delim(s, "js_str_utf16_len".len(), b'(', b')') == Ok(s.len() - 1)
    {
        let str_inner = &s["js_str_utf16_len(".len()..s.len() - 1];
        return Ok(MirExpr::StrLen {
            str_expr: Box::new(parse_cpp_expr(str_inner, ctx)?),
        });
    }

    // Helper calls: `js_bit_not`, `std::fmod`, `js_str_concat`, `js_bit_*`, `js_sh*`, `js_arr_get<T>`
    if s.starts_with("js_bit_not(")
        && find_matching_delim(s, "js_bit_not".len(), b'(', b')') == Ok(s.len() - 1)
    {
        let arg = &s["js_bit_not(".len()..s.len() - 1];
        return Ok(MirExpr::Unary {
            op: UnOp::BitNot,
            expr: Box::new(parse_cpp_expr(arg, ctx)?),
        });
    }
    for (prefix, bop) in [
        ("js_str_concat(", BinOp::StrConcat),
        ("std::fmod(", BinOp::Rem),
        ("js_bit_and(", BinOp::BitAnd),
        ("js_bit_or(", BinOp::BitOr),
        ("js_bit_xor(", BinOp::BitXor),
        ("js_shl(", BinOp::Shl),
        ("js_shr_s(", BinOp::ShrSigned),
        ("js_shr_u(", BinOp::ShrUnsigned),
    ] {
        if s.starts_with(prefix)
            && find_matching_delim(s, prefix.len() - 1, b'(', b')') == Ok(s.len() - 1)
        {
            let args_s = &s[prefix.len()..s.len() - 1];
            let args = split_top_level_delim(args_s, b',');
            if args.len() == 2 {
                let lhs_e = parse_cpp_expr(args[0], ctx)?;
                let rhs_e = parse_cpp_expr(args[1], ctx)?;
                if !(is_cpp_seq_temp_str(args[0], ctx) && is_cpp_seq_temp_str(args[1], ctx))
                    && (cpp_expr_may_effect_or_trap(&lhs_e) || cpp_expr_may_effect_or_trap(&rhs_e))
                {
                    return Err(format!(
                        "UnsequencedCppBinaryHelperForbidden in '{s}': side-effecting or trapping operands require '[&]() {{ auto s_... }}()' sequencing"
                    ));
                }
                return Ok(MirExpr::Binary {
                    op: bop,
                    lhs: Box::new(lhs_e),
                    rhs: Box::new(rhs_e),
                });
            }
        }
    }

    if s.starts_with("js_arr_get<") {
        let close_a = find_matching_delim(s, "js_arr_get".len(), b'<', b'>')?;
        if close_a + 1 < s.len()
            && s.as_bytes()[close_a + 1] == b'('
            && find_matching_delim(s, close_a + 1, b'(', b')') == Ok(s.len() - 1)
        {
            let elem_ty = parse_cpp_type(&s["js_arr_get<".len()..close_a])?;
            let args_s = &s[close_a + 2..s.len() - 1];
            let args = split_top_level_delim(args_s, b',');
            if args.len() != 2 {
                return Err(format!("Expected 2 args in js_arr_get: '{s}'"));
            }
            let array_e = parse_cpp_expr(args[0], ctx)?;
            let index_e = parse_cpp_expr(args[1], ctx)?;
            if !(is_cpp_seq_temp_str(args[0], ctx) && is_cpp_seq_temp_str(args[1], ctx))
                && (cpp_expr_may_effect_or_trap(&array_e) || cpp_expr_may_effect_or_trap(&index_e))
            {
                return Err(format!(
                    "UnsequencedCppArrayGetForbidden in '{s}': side-effecting or trapping js_arr_get operands require '[&]() {{ auto s_... }}()' sequencing"
                ));
            }
            return Ok(MirExpr::ArrayGet {
                array: Box::new(array_e),
                index: Box::new(index_e),
                elem_ty,
            });
        }
    }

    // `std::make_shared<std::vector<T>>(std::initializer_list<T>{...})`
    if s.starts_with("std::make_shared<std::vector<") {
        let outer_close = find_matching_delim(s, "std::make_shared".len(), b'<', b'>')?;
        let paren_open = outer_close + 1;
        if paren_open < s.len() && s.as_bytes()[paren_open] == b'(' {
            let paren_close = find_matching_delim(s, paren_open, b'(', b')')?;
            if paren_close == s.len() - 1 {
                if outer_close == 0 || s.as_bytes()[outer_close - 1] != b'>' {
                    return Err(format!(
                        "Malformed std::make_shared<std::vector<T>> in '{s}'"
                    ));
                }
                let vec_ty_s = &s["std::make_shared<std::vector<".len()..outer_close - 1];
                let elem_ty = parse_cpp_type(vec_ty_s)?;
                let init_inner = s[paren_open + 1..paren_close].trim();
                let brace_open = init_inner
                    .find('{')
                    .ok_or_else(|| format!("Missing '{{' in AllocArray '{s}'"))?;
                let brace_close = find_matching_delim(init_inner, brace_open, b'{', b'}')?;
                if brace_close != init_inner.len() - 1 {
                    return Err(format!(
                        "Trailing tokens in C++ AllocArray initializer '{s}'"
                    ));
                }
                let init_head = init_inner[..brace_open].trim();
                let Some(init_ty_s) = init_head
                    .strip_prefix("std::initializer_list<")
                    .and_then(|r| r.strip_suffix('>'))
                else {
                    return Err(format!(
                        "NonCanonicalCppAllocArrayInit (expected std::initializer_list<T>{{...}}): '{init_inner}'"
                    ));
                };
                if parse_cpp_type(init_ty_s)? != elem_ty {
                    return Err(format!("MismatchedCppAllocArrayElemType in '{init_inner}'"));
                }
                let elems_s = &init_inner[brace_open + 1..brace_close];
                let mut elems = Vec::new();
                for el in split_top_level_delim(elems_s, b',') {
                    elems.push(parse_cpp_expr(el, ctx)?);
                }
                return Ok(MirExpr::AllocArray { elem_ty, elems });
            }
        }
    }

    // `std::shared_ptr<Rec_S>(new Rec_S{...})`
    if s.starts_with("std::shared_ptr<Rec_") {
        let close_a = find_matching_delim(s, "std::shared_ptr".len(), b'<', b'>')?;
        let paren_open = close_a + 1;
        if paren_open < s.len() && s.as_bytes()[paren_open] == b'(' {
            let paren_close = find_matching_delim(s, paren_open, b'(', b')')?;
            if paren_close == s.len() - 1 {
                let rec_san = &s["std::shared_ptr<Rec_".len()..close_a];
                let record_name = unsanitize_ident(rec_san)?;
                let new_inner = s[paren_open + 1..paren_close].trim();
                let brace_open = new_inner
                    .find('{')
                    .ok_or_else(|| format!("Missing '{{' in AllocRecord '{s}'"))?;
                let brace_close = find_matching_delim(new_inner, brace_open, b'{', b'}')?;
                if brace_close != new_inner.len() - 1
                    || new_inner[..brace_open].trim() != format!("new Rec_{rec_san}")
                {
                    return Err(format!(
                        "NonCanonicalCppAllocRecord (expected new Rec_{rec_san}{{...}}): '{new_inner}'"
                    ));
                }
                let vals_s = &new_inner[brace_open + 1..brace_close];
                let schema = ctx
                    .records
                    .get(&record_name)
                    .ok_or_else(|| format!("Unknown record schema '{record_name}'"))?;
                let val_parts = split_top_level_delim(vals_s, b',');
                if val_parts.len() != schema.len() {
                    return Err(format!(
                        "Field count mismatch in AllocRecord '{record_name}': {} vs {}",
                        val_parts.len(),
                        schema.len()
                    ));
                }
                let mut fields = Vec::with_capacity(schema.len());
                for ((fname, _), vp) in schema.iter().zip(val_parts.iter()) {
                    fields.push((fname.clone(), parse_cpp_expr(vp, ctx)?));
                }
                return Ok(MirExpr::AllocRecord {
                    record_name,
                    fields,
                });
            }
        }
    }

    // `std::function<Ret(Params)>([cap_env = ...](...) -> Ret { [return] fn_F(...); })`
    if s.starts_with("std::function<") {
        let close_a = find_matching_delim(s, "std::function".len(), b'<', b'>')?;
        let paren_open = close_a + 1;
        if paren_open < s.len() && s.as_bytes()[paren_open] == b'(' {
            let paren_close = find_matching_delim(s, paren_open, b'(', b')')?;
            if paren_close == s.len() - 1 {
                let clo_ty = parse_cpp_type(&s[..=close_a])?;
                let (param_types, ret_type) = match clo_ty {
                    MirType::Closure { params, ret } => (params, *ret),
                    _ => unreachable!(),
                };
                let lam = s[paren_open + 1..paren_close].trim();
                if !lam.starts_with('[') {
                    return Err(format!("Expected lambda '[' in C++ MakeClosure '{s}'"));
                }
                let cap_close = find_matching_delim(lam, 0, b'[', b']')?;
                let cap_init_s = lam[1..cap_close]
                    .strip_prefix("cap_env =")
                    .ok_or_else(|| format!("Missing cap_env in MakeClosure '{s}'"))?
                    .trim();
                let env_alloc = parse_cpp_expr(cap_init_s, ctx)?;
                let (env_record, captures) = match env_alloc {
                    MirExpr::AllocRecord {
                        record_name,
                        fields,
                    } => (record_name, fields),
                    other => return Err(format!("Expected AllocRecord in cap_env, got {other:?}")),
                };
                let lam_param_open = lam[cap_close + 1..]
                    .find('(')
                    .map(|o| cap_close + 1 + o)
                    .ok_or_else(|| "Missing '(' for C++ MakeClosure lambda params".to_string())?;
                if !lam[cap_close + 1..lam_param_open].trim().is_empty() {
                    return Err(format!(
                        "Unexpected tokens before '(' in C++ MakeClosure '{lam}'"
                    ));
                }
                let lam_param_close = find_matching_delim(lam, lam_param_open, b'(', b')')?;
                let raw_lam_params =
                    split_top_level_type_list(&lam[lam_param_open + 1..lam_param_close]);
                if raw_lam_params.len() != param_types.len() {
                    return Err(format!(
                        "MakeClosureParamArityMismatch in C++: expected {}, got {}",
                        param_types.len(),
                        raw_lam_params.len()
                    ));
                }
                let mut lam_param_names = Vec::with_capacity(param_types.len());
                for (idx, (lp, exp_pty)) in
                    raw_lam_params.iter().zip(param_types.iter()).enumerate()
                {
                    let (pty_s, pname) = split_type_and_name(lp)?;
                    let actual_pty = parse_cpp_type(pty_s)?;
                    if &actual_pty != exp_pty {
                        return Err(format!(
                            "MakeClosureLambdaParamTypeMismatch in C++: expected {exp_pty:?}, got {actual_pty:?} in '{lp}'"
                        ));
                    }
                    let exp_pname = format!("a_{idx}");
                    if pname != exp_pname {
                        return Err(format!(
                            "NonCanonicalCppMakeClosureParamName: expected '{exp_pname}', got '{pname}'"
                        ));
                    }
                    lam_param_names.push(pname.to_string());
                }
                let body_open = lam[lam_param_close + 1..]
                    .find('{')
                    .map(|o| lam_param_close + 1 + o)
                    .ok_or_else(|| "Missing lambda body '{'".to_string())?;
                let ret_annot = lam[lam_param_close + 1..body_open].trim();
                if let Some(ret_s) = ret_annot.strip_prefix("->") {
                    if parse_cpp_type(ret_s)? != ret_type {
                        return Err(format!("MakeClosureRetTypeMismatch in C++: '{ret_annot}'"));
                    }
                } else {
                    return Err(format!(
                        "Malformed C++ MakeClosure return annotation '{ret_annot}'"
                    ));
                }
                let body_close = find_matching_delim(lam, body_open, b'{', b'}')?;
                if body_close != lam.len() - 1 {
                    return Err(format!(
                        "Trailing tokens after C++ MakeClosure lambda '{lam}'"
                    ));
                }
                let body_inner = lam[body_open + 1..body_close].trim();
                let body_stmts = split_top_level_delim(body_inner, b';');
                if body_stmts.len() != 2 || !body_stmts[1].is_empty() {
                    return Err(format!(
                        "NonCanonicalCppMakeClosureBody (expected single forward call): '{body_inner}'"
                    ));
                }
                let call_s = if ret_type == MirType::Unit {
                    if body_stmts[0].starts_with("return ") {
                        return Err(format!(
                            "NonCanonicalCppVoidMakeClosureReturnForbidden: '{body_inner}'"
                        ));
                    }
                    body_stmts[0].trim()
                } else {
                    body_stmts[0]
                        .strip_prefix("return ")
                        .ok_or_else(|| {
                            format!(
                                "NonCanonicalCppMakeClosureMissingReturn: expected 'return ...;' in '{body_inner}'"
                            )
                        })?
                        .trim()
                };
                let fn_open_p = call_s
                    .find('(')
                    .ok_or_else(|| format!("Malformed closure forward call '{call_s}'"))?;
                if find_matching_delim(call_s, fn_open_p, b'(', b')') != Ok(call_s.len() - 1) {
                    return Err(format!("Malformed closure forward call parens '{call_s}'"));
                }
                let fn_san = call_s[..fn_open_p]
                    .strip_prefix("fn_")
                    .ok_or_else(|| "Expected fn_ in closure forward call".to_string())?;
                let func_name = unsanitize_ident(fn_san)?;
                let fwd_args =
                    split_top_level_delim(&call_s[fn_open_p + 1..call_s.len() - 1], b',');
                let mut expected_fwd = vec!["cap_env".to_string()];
                expected_fwd.extend(lam_param_names);
                if fwd_args != expected_fwd {
                    return Err(format!(
                        "NonCanonicalCppMakeClosureForwardArgs: got {fwd_args:?}, expected {expected_fwd:?}"
                    ));
                }
                return Ok(MirExpr::MakeClosure {
                    func_name,
                    env_record,
                    captures,
                    param_types,
                    ret_type,
                });
            }
        }
    }

    // Direct call `fn_<name>(...)`
    if let Some(after_fn) = s.strip_prefix("fn_") {
        if let Some(open_p_rel) = after_fn.find('(') {
            let cand_ident = &after_fn[..open_p_rel];
            if cand_ident
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && find_matching_delim(s, 3 + open_p_rel, b'(', b')') == Ok(s.len() - 1)
            {
                let callee = unsanitize_ident(cand_ident)?;
                let args_s = &s[3 + open_p_rel + 1..s.len() - 1];
                let raw_args = split_top_level_delim(args_s, b',');
                let mut args = Vec::with_capacity(raw_args.len());
                for a in &raw_args {
                    args.push(parse_cpp_expr(a, ctx)?);
                }
                if args.len() >= 2
                    && !raw_args.iter().all(|ra| is_cpp_seq_temp_str(ra, ctx))
                    && args.iter().any(cpp_expr_may_effect_or_trap)
                {
                    return Err(format!(
                        "UnsequencedCppCallArgumentsForbidden in '{s}': multi-argument C++20 call with side effects/traps requires '[&]() {{ auto s_... }}()' sequencing"
                    ));
                }
                return Ok(MirExpr::Call { callee, args });
            }
        }
    }

    // Local variable `v_<name>`
    if let Some(v_san) = s.strip_prefix("v_") {
        if !v_san.is_empty()
            && v_san
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            let raw_name = unsanitize_ident(v_san)?;
            return Ok(MirExpr::Var(ctx.resolve_local_name(&raw_name)));
        }
    }

    // Postfix forms starting with `(<inner>)...`:
    //   1. RecordGet: `(<rec>)->f_<field>`
    //   2. CallClosure: `(<clo>)(<args>)`
    if s.starts_with('(') {
        let first_close = find_matching_delim(s, 0, b'(', b')')?;
        if first_close + 1 < s.len() {
            let suffix = &s[first_close + 1..];
            if let Some(f_san) = suffix.strip_prefix("->f_") {
                if !f_san.is_empty()
                    && f_san
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    let rec_e = parse_cpp_expr(&s[1..first_close], ctx)?;
                    let field = unsanitize_ident(f_san)?;
                    let (record_name, field_ty) = ctx.resolve_record_field(&rec_e, &field)?;
                    return Ok(MirExpr::RecordGet {
                        record: Box::new(rec_e),
                        record_name,
                        field,
                        field_ty,
                    });
                }
            }
            if suffix.starts_with('(')
                && find_matching_delim(suffix, 0, b'(', b')') == Ok(suffix.len() - 1)
            {
                let clo_e = parse_cpp_expr(&s[1..first_close], ctx)?;
                let clo_ty = ctx.infer_expr_type(&clo_e)?;
                let ret_type = match clo_ty {
                    MirType::Closure { ret, .. } => *ret,
                    other => return Err(format!("Expected Closure in CallClosure, got {other:?}")),
                };
                let args_s = &suffix[1..suffix.len() - 1];
                let raw_args = split_top_level_delim(args_s, b',');
                let mut args = Vec::with_capacity(raw_args.len());
                for a in &raw_args {
                    args.push(parse_cpp_expr(a, ctx)?);
                }
                if !args.is_empty()
                    && !(is_cpp_seq_temp_str(&s[1..first_close], ctx)
                        && raw_args.iter().all(|ra| is_cpp_seq_temp_str(ra, ctx)))
                    && (cpp_expr_may_effect_or_trap(&clo_e)
                        || args.iter().any(cpp_expr_may_effect_or_trap))
                {
                    return Err(format!(
                        "UnsequencedCppCallClosureForbidden in '{s}': C++20 closure invocation with side effects/traps requires '[&]() {{ auto s_... }}()' sequencing"
                    ));
                }
                return Ok(MirExpr::CallClosure {
                    closure: Box::new(clo_e),
                    args,
                    ret_type,
                });
            }
        }
    }

    // Parenthesized forms `(<inner>)`
    if is_enclosed_in_parens(s) {
        let inner = s[1..s.len() - 1].trim();
        // Floating-point `double` literal `(42.0)` / `(-5.0)` (rejects bare C++ `int` literals!)
        if let Some(n) = parse_target_double_lit(inner) {
            return Ok(MirExpr::NumLit(n));
        }
        // Unary `-` or `!`: `(-(<e>))` / `(!(<e>))`
        if let Some(neg_sub) = inner.strip_prefix("-(").and_then(|r| r.strip_suffix(')')) {
            if is_enclosed_in_parens(&inner[1..]) {
                return Ok(MirExpr::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(parse_cpp_expr(neg_sub, ctx)?),
                });
            }
        }
        if let Some(not_sub) = inner.strip_prefix("!(").and_then(|r| r.strip_suffix(')')) {
            if is_enclosed_in_parens(&inner[1..]) {
                return Ok(MirExpr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(parse_cpp_expr(not_sub, ctx)?),
                });
            }
        }
        // Ternary `((c) ? (t) : (e))`
        if let Some((q_idx, c_idx)) = find_top_level_ternary(inner) {
            let cond_part = inner[..q_idx].trim();
            let then_part = inner[q_idx + 1..c_idx].trim();
            let else_part = inner[c_idx + 1..].trim();
            let cond_e = unwrap_one_paren_and_parse_cpp(cond_part, ctx)?;
            if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
                return Err("NonBoolTernaryCondRefusedInCppDecompiler".to_string());
            }
            let then_e = unwrap_one_paren_and_parse_cpp(then_part, ctx)?;
            let else_e = unwrap_one_paren_and_parse_cpp(else_part, ctx)?;
            if ctx.infer_expr_type(&then_e).ok() == Some(MirType::Unit)
                || ctx.infer_expr_type(&else_e).ok() == Some(MirType::Unit)
            {
                return Err("VoidTernaryRefusedInCppDecompiler".to_string());
            }
            return Ok(MirExpr::Ternary {
                cond: Box::new(cond_e),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            });
        }
        // Binary `((l) <op> (r))`
        if let Some((lhs_s, op_s, rhs_s)) = find_top_level_binop(inner, false) {
            if op_s == "||"
                && (find_top_level_binop(lhs_s.trim(), false)
                    .is_some_and(|(_, iop, _)| iop == "&&")
                    || find_top_level_binop(rhs_s.trim(), false)
                        .is_some_and(|(_, iop, _)| iop == "&&"))
            {
                return Err(format!(
                    "UnparenthesizedAndInsideOrForbidden in '{s}': rejected by '-Werror,-Wlogical-op-parentheses'"
                ));
            }
            let is_cmp_op = matches!(op_s, "==" | "!=" | "<" | "<=" | ">" | ">=");
            let lhs_e = unwrap_one_paren_and_parse_cpp(lhs_s, ctx)?;
            let (rhs_e, rhs_had_self_cast) = if is_cmp_op {
                if let Some(sc_inner) = try_unwrap_cpp_self_cast(rhs_s) {
                    let re = parse_cpp_expr(sc_inner, ctx)?;
                    if lhs_e != re || !matches!(&lhs_e, MirExpr::Var(_) | MirExpr::RecordGet { .. })
                    {
                        return Err(format!(
                            "NonCanonicalCppSelfCastForbidden: self-cast RHS does not match LHS lvalue in '{s}'"
                        ));
                    }
                    (re, true)
                } else {
                    (unwrap_one_paren_and_parse_cpp(rhs_s, ctx)?, false)
                }
            } else {
                (unwrap_one_paren_and_parse_cpp(rhs_s, ctx)?, false)
            };
            let bop = match op_s {
                "+" => {
                    if ctx.infer_expr_type(&lhs_e)? == MirType::Str {
                        BinOp::StrConcat
                    } else {
                        BinOp::Add
                    }
                }
                "-" => BinOp::Sub,
                "*" => BinOp::Mul,
                "/" => BinOp::Div,
                "==" => BinOp::Eq,
                "!=" => BinOp::Ne,
                "<" => BinOp::Lt,
                "<=" => BinOp::Le,
                ">" => BinOp::Gt,
                ">=" => BinOp::Ge,
                "&&" => BinOp::And,
                "||" => BinOp::Or,
                other => return Err(format!("Unsupported C++ binary op '{other}'")),
            };
            if !matches!(bop, BinOp::And | BinOp::Or)
                && !(is_cpp_seq_temp_str(lhs_s, ctx) && is_cpp_seq_temp_str(rhs_s, ctx))
                && (cpp_expr_may_effect_or_trap(&lhs_e) || cpp_expr_may_effect_or_trap(&rhs_e))
            {
                return Err(format!(
                    "UnsequencedCppBinaryOperandsForbidden in '{s}': side-effecting or trapping C++20 binary operands require '[&]() {{ auto s_... }}()' sequencing"
                ));
            }
            if is_cmp_op
                && !(is_cpp_seq_temp_str(lhs_s, ctx) && is_cpp_seq_temp_str(rhs_s, ctx))
                && lhs_e == rhs_e
                && matches!(&lhs_e, MirExpr::Var(_) | MirExpr::RecordGet { .. })
                && ctx.infer_expr_type(&lhs_e)? == MirType::Bool
                && !rhs_had_self_cast
            {
                return Err(format!(
                    "CppBoolTautologicalSelfCompareForbidden in '{s}': rejected by '-Werror,-Wtautological-compare'"
                ));
            }
            let bin_e = MirExpr::Binary {
                op: bop,
                lhs: Box::new(lhs_e),
                rhs: Box::new(rhs_e),
            };
            let _ = ctx.infer_expr_type(&bin_e)?;
            return Ok(bin_e);
        }
        return parse_cpp_expr(inner, ctx);
    }

    // Unparenthesized condition fallback (from `strip_outer_parens` in `if (...)` / `for (; ...; )`)
    if let Some(n) = parse_target_double_lit(s) {
        return Ok(MirExpr::NumLit(n));
    }
    if let Some(neg_sub) = s.strip_prefix("-(").and_then(|r| r.strip_suffix(')')) {
        if is_enclosed_in_parens(&s[1..]) {
            return Ok(MirExpr::Unary {
                op: UnOp::Neg,
                expr: Box::new(parse_cpp_expr(neg_sub, ctx)?),
            });
        }
    }
    if let Some(not_sub) = s.strip_prefix("!(").and_then(|r| r.strip_suffix(')')) {
        if is_enclosed_in_parens(&s[1..]) {
            return Ok(MirExpr::Unary {
                op: UnOp::Not,
                expr: Box::new(parse_cpp_expr(not_sub, ctx)?),
            });
        }
    }
    if let Some((q_idx, c_idx)) = find_top_level_ternary(s) {
        let cond_e = unwrap_one_paren_and_parse_cpp(s[..q_idx].trim(), ctx)?;
        if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
            return Err("NonBoolTernaryCondRefusedInCppDecompiler".to_string());
        }
        let then_e = unwrap_one_paren_and_parse_cpp(s[q_idx + 1..c_idx].trim(), ctx)?;
        let else_e = unwrap_one_paren_and_parse_cpp(s[c_idx + 1..].trim(), ctx)?;
        if ctx.infer_expr_type(&then_e).ok() == Some(MirType::Unit)
            || ctx.infer_expr_type(&else_e).ok() == Some(MirType::Unit)
        {
            return Err("VoidTernaryRefusedInCppDecompiler".to_string());
        }
        return Ok(MirExpr::Ternary {
            cond: Box::new(cond_e),
            then_e: Box::new(then_e),
            else_e: Box::new(else_e),
        });
    }
    if let Some((lhs_s, op_s, rhs_s)) = find_top_level_binop(s, false) {
        if op_s == "||"
            && (find_top_level_binop(lhs_s.trim(), false).is_some_and(|(_, iop, _)| iop == "&&")
                || find_top_level_binop(rhs_s.trim(), false).is_some_and(|(_, iop, _)| iop == "&&"))
        {
            return Err(format!(
                "UnparenthesizedAndInsideOrForbidden in '{s}': rejected by '-Werror,-Wlogical-op-parentheses'"
            ));
        }
        let is_cmp_op = matches!(op_s, "==" | "!=" | "<" | "<=" | ">" | ">=");
        let lhs_e = unwrap_one_paren_and_parse_cpp(lhs_s, ctx)?;
        let (rhs_e, rhs_had_self_cast) = if is_cmp_op {
            if let Some(sc_inner) = try_unwrap_cpp_self_cast(rhs_s) {
                let re = parse_cpp_expr(sc_inner, ctx)?;
                if lhs_e != re || !matches!(&lhs_e, MirExpr::Var(_) | MirExpr::RecordGet { .. }) {
                    return Err(format!(
                        "NonCanonicalCppSelfCastForbidden: self-cast RHS does not match LHS lvalue in '{s}'"
                    ));
                }
                (re, true)
            } else {
                (unwrap_one_paren_and_parse_cpp(rhs_s, ctx)?, false)
            }
        } else {
            (unwrap_one_paren_and_parse_cpp(rhs_s, ctx)?, false)
        };
        let bop = match op_s {
            "+" => {
                if ctx.infer_expr_type(&lhs_e)? == MirType::Str {
                    BinOp::StrConcat
                } else {
                    BinOp::Add
                }
            }
            "-" => BinOp::Sub,
            "*" => BinOp::Mul,
            "/" => BinOp::Div,
            "==" => BinOp::Eq,
            "!=" => BinOp::Ne,
            "<" => BinOp::Lt,
            "<=" => BinOp::Le,
            ">" => BinOp::Gt,
            ">=" => BinOp::Ge,
            "&&" => BinOp::And,
            "||" => BinOp::Or,
            other => return Err(format!("Unsupported C++ binary op '{other}'")),
        };
        if !matches!(bop, BinOp::And | BinOp::Or)
            && !(is_cpp_seq_temp_str(lhs_s, ctx) && is_cpp_seq_temp_str(rhs_s, ctx))
            && (cpp_expr_may_effect_or_trap(&lhs_e) || cpp_expr_may_effect_or_trap(&rhs_e))
        {
            return Err(format!(
                "UnsequencedCppBinaryOperandsForbidden in '{s}': side-effecting or trapping C++20 binary operands require '[&]() {{ auto s_... }}()' sequencing"
            ));
        }
        if is_cmp_op
            && !(is_cpp_seq_temp_str(lhs_s, ctx) && is_cpp_seq_temp_str(rhs_s, ctx))
            && lhs_e == rhs_e
            && matches!(&lhs_e, MirExpr::Var(_) | MirExpr::RecordGet { .. })
            && ctx.infer_expr_type(&lhs_e)? == MirType::Bool
            && !rhs_had_self_cast
        {
            return Err(format!(
                "CppBoolTautologicalSelfCompareForbidden in '{s}': rejected by '-Werror,-Wtautological-compare'"
            ));
        }
        let bin_e = MirExpr::Binary {
            op: bop,
            lhs: Box::new(lhs_e),
            rhs: Box::new(rhs_e),
        };
        let _ = ctx.infer_expr_type(&bin_e)?;
        return Ok(bin_e);
    }

    Err(format!("Unrecognized C++20 expression: '{s}'"))
}

fn unwrap_one_paren_and_parse_cpp(s: &str, ctx: &TargetDecompCtx) -> Result<MirExpr, String> {
    let t = s.trim();
    if is_enclosed_in_parens(t) {
        parse_cpp_expr(&t[1..t.len() - 1], ctx)
    } else {
        parse_cpp_expr(t, ctx)
    }
}

// ----------------------------------------------------------------------------
// 6B. Live C# 13 -> `MirProgram` Decompiler (`parse_emitted_csharp_to_mir`)
// ----------------------------------------------------------------------------

fn parse_cs_type(s: &str) -> Result<MirType, String> {
    let t = s.trim();
    match t {
        "double" => Ok(MirType::Num),
        "bool" => Ok(MirType::Bool),
        "string" => Ok(MirType::Str),
        "void" => Ok(MirType::Unit),
        "Action" => Ok(MirType::Closure {
            params: Vec::new(),
            ret: Box::new(MirType::Unit),
        }),
        _ => {
            if let Some(inner) = t.strip_prefix("List<").and_then(|r| r.strip_suffix('>')) {
                let elem_ty = parse_cs_type(inner)?;
                validate_mir_value_type(&elem_ty)?;
                return Ok(MirType::Array(Box::new(elem_ty)));
            }
            if let Some(inner) = t.strip_prefix("Action<").and_then(|r| r.strip_suffix('>')) {
                let parts = split_top_level_type_list(inner);
                if parts.is_empty() || parts.len() > 16 {
                    return Err(format!("Invalid Action<> arity in C# type '{t}'"));
                }
                let mut params = Vec::with_capacity(parts.len());
                for p in parts {
                    let pty = parse_cs_type(p)?;
                    validate_mir_value_type(&pty)?;
                    params.push(pty);
                }
                return Ok(MirType::Closure {
                    params,
                    ret: Box::new(MirType::Unit),
                });
            }
            if let Some(inner) = t.strip_prefix("Func<").and_then(|r| r.strip_suffix('>')) {
                let parts = split_top_level_type_list(inner);
                if parts.is_empty() || parts.len() > 17 {
                    return Err(format!("Invalid Func<> arity in C# type '{t}'"));
                }
                let ret_ty = parse_cs_type(parts[parts.len() - 1])?;
                validate_mir_value_type(&ret_ty)?;
                let mut params = Vec::with_capacity(parts.len() - 1);
                for &p in &parts[..parts.len() - 1] {
                    let pty = parse_cs_type(p)?;
                    validate_mir_value_type(&pty)?;
                    params.push(pty);
                }
                return Ok(MirType::Closure {
                    params,
                    ret: Box::new(ret_ty),
                });
            }
            if let Some(r_san) = t.strip_prefix("Rec_") {
                return Ok(MirType::Record(unsanitize_ident(r_san)?));
            }
            Err(format!("Unrecognized C# 13 MIR type '{t}'"))
        }
    }
}

/// Decompile self-contained C# 13 emitted by `emit_csharp_program` directly back into `MirProgram`.
pub fn parse_emitted_csharp_to_mir(cs_src: &str) -> Result<MirProgram, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;
    let footer_pos = find_line_anchored_footer_positions_for_lang(cs_src, SourceLang::CSharp13);
    let live = match footer_pos.first() {
        Some(&idx) => &cs_src[..idx],
        None => cs_src,
    };
    let rest = live
        .strip_prefix(CSHARP_RUNTIME_HEADER)
        .ok_or_else(|| "CsharpDecompileError: runtime header mismatch or tampered".to_string())?;

    let prog_marker = "public static class BabelJsProgram {";
    let prog_idx = rest
        .find(prog_marker)
        .ok_or_else(|| "CsharpDecompileError: missing 'BabelJsProgram' class".to_string())?;

    let records_section = &rest[..prog_idx];
    let mut records = Vec::new();
    let mut record_map = HashMap::new();

    let mut rpos = 0usize;
    let rbytes = records_section.as_bytes();
    while rpos < rbytes.len() {
        while rpos < rbytes.len() && rbytes[rpos].is_ascii_whitespace() {
            rpos += 1;
        }
        if rpos >= rbytes.len() {
            break;
        }
        let rem = &records_section[rpos..];
        let after_cls = rem
            .strip_prefix("public sealed class Rec_")
            .ok_or_else(|| {
                format!(
                    "Unexpected C# top-level item near '{}'",
                    prefix_preview(rem, 60)
                )
            })?;
        let brace_rel = after_cls
            .find('{')
            .ok_or_else(|| "Missing '{' in C# record class".to_string())?;
        let rec_san = after_cls[..brace_rel].trim();
        let rec_name = unsanitize_ident(rec_san)?;
        let abs_open = rpos + "public sealed class Rec_".len() + brace_rel;
        let abs_close = find_matching_delim(records_section, abs_open, b'{', b'}')?;
        let cls_inner = &records_section[abs_open + 1..abs_close];
        let mut fields = Vec::new();
        let mut ctor_header_line: Option<String> = None;
        let mut ctor_assigns = Vec::new();
        for item in split_record_member_items(cls_inner) {
            let lt = item.as_str();
            if lt.is_empty() {
                continue;
            }
            if let Some(fdecl) = lt.strip_prefix("public ") {
                if fdecl.contains('(') {
                    if ctor_header_line.is_some() {
                        return Err(format!(
                            "DuplicateCsharpRecordCtor in Rec_{rec_san}: '{lt}'"
                        ));
                    }
                    let Some(open_b) = fdecl.find('{') else {
                        return Err(format!(
                            "NonCanonicalCsharpRecordCtorHeader in Rec_{rec_san}: '{lt}'"
                        ));
                    };
                    if !fdecl.starts_with(&format!("Rec_{rec_san}(")) || !fdecl.ends_with('}') {
                        return Err(format!(
                            "NonCanonicalCsharpRecordCtorHeader in Rec_{rec_san}: '{lt}'"
                        ));
                    }
                    let hdr_with_brace = format!("{} {{", fdecl[..open_b].trim_end());
                    let inner_assigns = &fdecl[open_b + 1..fdecl.len() - 1];
                    for a_seg in split_record_member_items(inner_assigns) {
                        ctor_assigns.push(a_seg);
                    }
                    ctor_header_line = Some(hdr_with_brace);
                    continue;
                }
                let no_semi = fdecl
                    .strip_suffix(';')
                    .ok_or_else(|| format!("Missing ';' on C# field '{lt}'"))?;
                let (fty_s, f_sym) = split_type_and_name(no_semi)?;
                let f_raw = f_sym
                    .strip_prefix("f_")
                    .ok_or_else(|| format!("Expected f_ field in '{lt}'"))?;
                fields.push((unsanitize_ident(f_raw)?, parse_cs_type(fty_s)?));
            } else {
                return Err(format!(
                    "Unexpected non-public member inside C# class Rec_{rec_san}: '{lt}'"
                ));
            }
        }
        let Some(ctor_hdr) = ctor_header_line else {
            return Err(format!("MissingCsharpRecordCtor in Rec_{rec_san}"));
        };
        let expected_cs_params: Vec<String> = fields
            .iter()
            .map(|(fnm, fty)| {
                format!(
                    "{} p_{}",
                    expected_cs_type_str(fty),
                    independent_sanitize_ident(fnm)
                )
            })
            .collect();
        let expected_ctor_hdr = format!("Rec_{rec_san}({}) {{", expected_cs_params.join(", "));
        if ctor_hdr != expected_ctor_hdr {
            return Err(format!(
                "TamperedCsharpRecordCtorParams in Rec_{rec_san}: got '{ctor_hdr}', expected '{expected_ctor_hdr}'"
            ));
        }
        let expected_ctor_assigns: Vec<String> = fields
            .iter()
            .map(|(fnm, _)| {
                let fs = independent_sanitize_ident(fnm);
                format!("this.f_{fs} = p_{fs};")
            })
            .collect();
        if ctor_assigns != expected_ctor_assigns {
            return Err(format!(
                "TamperedCsharpRecordCtorBody in Rec_{rec_san}: got {ctor_assigns:?}, expected {expected_ctor_assigns:?}"
            ));
        }
        let mut seen_f = BTreeSet::new();
        for (fnm, _) in &fields {
            if !seen_f.insert(fnm.clone()) {
                return Err(format!(
                    "DuplicateCsharpRecordField '{fnm}' in Rec_{rec_san}"
                ));
            }
        }
        if record_map
            .insert(rec_name.clone(), fields.clone())
            .is_some()
        {
            return Err(format!("DuplicateCsharpRecordClassForbidden: '{rec_name}'"));
        }
        records.push(RecordDef {
            name: rec_name,
            fields,
        });
        rpos = abs_close + 1;
    }

    let defined_cs_records: BTreeSet<String> = record_map.keys().cloned().collect();
    for rec in &records {
        for (_, fty) in &rec.fields {
            check_cpp_mir_type_structs_visible(fty, &defined_cs_records)?;
        }
    }

    let cls_open = prog_idx + prog_marker.len() - 1;
    let cls_close = find_matching_delim(rest, cls_open, b'{', b'}')?;
    if !rest[cls_close + 1..].trim().is_empty() {
        return Err("CsharpDecompileError: unexpected tokens after BabelJsProgram".to_string());
    }
    let methods_section = &rest[cls_open + 1..cls_close];

    let expected_main = "public static int Main() {\n        double ret = fn_main();\n        Console.WriteLine(\"__RETURN__:\" + ((ret == 0.0 && double.IsNegativeInfinity(1.0 / ret)) ? \"-0\" : JsRt.FmtNum(ret)));\n        return 0;\n    }";
    let main_pos = methods_section
        .rfind("public static int Main()")
        .ok_or_else(|| "CsharpDecompileError: missing Main()".to_string())?;
    let actual_main_lines: Vec<&str> = methods_section[main_pos..]
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let expected_main_lines: Vec<&str> = expected_main
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if actual_main_lines != expected_main_lines {
        return Err("CsharpDecompileError: tampered C# Main() epilogue".to_string());
    }

    let fns_section = &methods_section[..main_pos];
    let mut fn_ret_types = HashMap::new();
    let mut raw_fns: Vec<RawDecompFn> = Vec::new();

    let mut mpos = 0usize;
    let mbytes = fns_section.as_bytes();
    while mpos < mbytes.len() {
        while mpos < mbytes.len() && mbytes[mpos].is_ascii_whitespace() {
            mpos += 1;
        }
        if mpos >= mbytes.len() {
            break;
        }
        let rem = &fns_section[mpos..];
        let after_pub = rem.strip_prefix("public static ").ok_or_else(|| {
            format!(
                "Expected 'public static' method near '{}'",
                prefix_preview(rem, 60)
            )
        })?;
        let fn_idx = after_pub
            .find(" fn_")
            .ok_or_else(|| "Missing ' fn_' in C# method header".to_string())?;
        let ret_ty = parse_cs_type(&after_pub[..fn_idx])?;
        check_cpp_mir_type_structs_visible(&ret_ty, &defined_cs_records)?;
        let after_fn = &after_pub[fn_idx + 4..];
        let open_p_rel = after_fn
            .find('(')
            .ok_or_else(|| "Missing '(' in C# method".to_string())?;
        let fn_name = unsanitize_ident(after_fn[..open_p_rel].trim())?;
        let abs_open_p = mpos + "public static ".len() + fn_idx + 4 + open_p_rel;
        let abs_close_p = find_matching_delim(fns_section, abs_open_p, b'(', b')')?;
        let params_s = &fns_section[abs_open_p + 1..abs_close_p];
        let mut params = Vec::new();
        for p in split_top_level_type_list(params_s) {
            let (pty_s, p_sym) = split_type_and_name(p)?;
            let p_raw = p_sym
                .strip_prefix("v_")
                .ok_or_else(|| format!("Expected v_ parameter in '{p}'"))?;
            let p_ty = parse_cs_type(pty_s)?;
            check_cpp_mir_type_structs_visible(&p_ty, &defined_cs_records)?;
            params.push((unsanitize_ident(p_raw)?, p_ty));
        }
        let max_cs_fn_params = if params.first().map(|(n, _)| n.as_str()) == Some("__env") {
            17
        } else {
            16
        };
        if params.len() > max_cs_fn_params {
            return Err(format!(
                "CsharpFunctionArityExceeds16 on '{fn_name}': {} parameters exceeds verified target limit",
                params.len()
            ));
        }
        let mut b_open = abs_close_p + 1;
        while b_open < mbytes.len() && mbytes[b_open].is_ascii_whitespace() {
            b_open += 1;
        }
        let b_close = find_matching_delim(fns_section, b_open, b'{', b'}')?;
        let body_str = fns_section[b_open + 1..b_close].to_string();
        if fn_ret_types
            .insert(fn_name.clone(), ret_ty.clone())
            .is_some()
        {
            return Err(format!("DuplicateCsharpMethodDefForbidden: '{fn_name}'"));
        }
        raw_fns.push((fn_name, params, ret_ty, body_str));
        mpos = b_close + 1;
    }

    let mut fn_param_types: HashMap<String, Vec<MirType>> = HashMap::new();
    for (fnm, fps, _, _) in &raw_fns {
        fn_param_types.insert(fnm.clone(), fps.iter().map(|(_, pt)| pt.clone()).collect());
    }
    let mut functions = Vec::with_capacity(raw_fns.len());
    for (name, params, ret_ty, body_str) in raw_fns {
        if name == "main" && (!params.is_empty() || ret_ty != MirType::Num) {
            return Err("InvalidCsharpEntryFnMainSignature".to_string());
        }
        let mut ctx = TargetDecompCtx::new(
            record_map.clone(),
            fn_param_types.clone(),
            fn_ret_types.clone(),
            ret_ty.clone(),
            &params,
        )?;
        let trimmed_body = strip_cs_synthetic_fn_trailer(&body_str, &ret_ty);
        let was_stripped = trimmed_body.len() < body_str.len();
        let stmts = parse_cs_stmt_block(trimmed_body, &mut ctx)?;
        let mut seq = seq_from_vec(stmts);
        if ret_ty != MirType::Unit && !js_mir_stmt_definitely_returns(&seq) {
            if was_stripped && matches!(ret_ty, MirType::Num | MirType::Bool | MirType::Str) {
                let mut ctx_full = TargetDecompCtx::new(
                    record_map.clone(),
                    fn_param_types.clone(),
                    fn_ret_types.clone(),
                    ret_ty.clone(),
                    &params,
                )?;
                seq = seq_from_vec(parse_cs_stmt_block(&body_str, &mut ctx_full)?);
            } else if !was_stripped && cs_stmt_roslyn_definitely_returns(&seq) {
                // `[R30-A-HIGH-03]`: Valid C# 13 method where Roslyn ECMA-334 §12.23 constant-expression
                // reachability (`if (true) { return ...; }`) proves no fallthrough: lower into `while (true)`
                // or append synthetic default return so `typecheck_program` (`stmts_definitely_return`) agrees!
                match &ret_ty {
                    MirType::Num => {
                        seq = seq_from_vec(vec![seq, MirStmt::Return(MirExpr::NumLit(0.0))]);
                    }
                    MirType::Bool => {
                        seq = seq_from_vec(vec![seq, MirStmt::Return(MirExpr::BoolLit(false))]);
                    }
                    MirType::Str => {
                        seq = seq_from_vec(vec![
                            seq,
                            MirStmt::Return(MirExpr::StrLit(String::new())),
                        ]);
                    }
                    _ => {
                        seq = MirStmt::While {
                            cond: MirExpr::BoolLit(true),
                            step: None,
                            body: Box::new(seq),
                        };
                    }
                }
            }
            if !js_mir_stmt_definitely_returns(&seq) {
                return Err(format!(
                    "CsharpNullOrMissingReturnFallthrough in '{name}': non-void C# 13 function does not return on all control-flow paths"
                ));
            }
        }
        check_cpp_stmt_structs_visible(&seq, &defined_cs_records)?;
        validate_loop_control_enclosed(&seq, 0)?;
        functions.push(MirFunction {
            name,
            params,
            ret_ty,
            body: seq,
        });
    }

    if !functions.iter().any(|f| f.name == "main") {
        return Err("MissingCsharpEntryFnMainDefinition".to_string());
    }
    let mut required_axioms = Vec::new();
    if functions.iter().any(|f| stmt_has_host_print(&f.body)) {
        required_axioms.push("host.console.log".to_string());
    }

    Ok(MirProgram {
        records,
        functions,
        required_axioms,
    })
}

fn parse_cs_stmt_block(src: &str, ctx: &mut TargetDecompCtx) -> Result<Vec<MirStmt>, String> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos >= bytes.len() {
            break;
        }
        let rem = &src[pos..];

        // Void-function `Return(e)` lowered as `{ <e>; return; }`
        if rem.starts_with('{') {
            let close_b = find_matching_delim(src, pos, b'{', b'}')?;
            let inner = src[pos + 1..close_b].trim();
            let parts = split_top_level_delim(inner, b';');
            if parts.len() == 3 && parts[1] == "return" && parts[2].is_empty() {
                if ctx.cur_ret_ty != MirType::Unit {
                    return Err(
                        "InvalidCsVoidReturnBlockInNonVoidMethod: '{ <e>; return; }' is only valid in void C# 13 methods"
                            .to_string(),
                    );
                }
                let e = parse_cs_expr(parts[0], ctx)?;
                if !matches!(e, MirExpr::Call { .. } | MirExpr::CallClosure { .. }) {
                    return Err(format!(
                        "Cs0201InvalidStatementExpressionInVoidReturnBlock: expected Call or CallClosure, got '{}'",
                        parts[0]
                    ));
                }
                let st = MirStmt::Return(e);
                ctx.validate_simple_stmt_types(&st)?;
                out.push(st);
                pos = close_b + 1;
                continue;
            }
            return Err(format!("Unexpected C# block statement '{inner}'"));
        }

        if rem.starts_with("if (") {
            let open_p = pos + 3;
            let close_p = find_matching_delim(src, open_p, b'(', b')')?;
            let cond_e = parse_cs_expr(&src[open_p + 1..close_p], ctx)?;
            if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
                return Err("NonBoolCsharpIfConditionForbidden".to_string());
            }
            let mut cur = close_p + 1;
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            let close_then = find_matching_delim(src, cur, b'{', b'}')?;
            let mut then_ctx = ctx.clone();
            let then_stmts = parse_cs_stmt_block(&src[cur + 1..close_then], &mut then_ctx)?;
            cur = close_then + 1;
            let saved = cur;
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            let else_s = if src[cur..].starts_with("else")
                && src[cur + 4..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace() || c == '{')
            {
                cur += 4;
                while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                    cur += 1;
                }
                let close_else = find_matching_delim(src, cur, b'{', b'}')?;
                let mut else_ctx = ctx.clone();
                let es = parse_cs_stmt_block(&src[cur + 1..close_else], &mut else_ctx)?;
                pos = close_else + 1;
                seq_from_vec(es)
            } else {
                pos = saved;
                MirStmt::Skip
            };
            out.push(MirStmt::If {
                cond: cond_e,
                then_s: Box::new(seq_from_vec(then_stmts)),
                else_s: Box::new(else_s),
            });
            continue;
        }

        if rem.starts_with("for (;") {
            let open_p = pos + 4;
            let close_p = find_matching_delim(src, open_p, b'(', b')')?;
            let header_parts = split_top_level_delim(&src[open_p + 1..close_p], b';');
            if header_parts.len() != 3 {
                return Err(format!(
                    "Malformed C# for header: '{}'",
                    &src[open_p..=close_p]
                ));
            }
            let cond_e = parse_cs_expr(header_parts[1], ctx)?;
            if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
                return Err("NonBoolCsharpForConditionForbidden".to_string());
            }
            let step_opt = if header_parts[2].is_empty() {
                None
            } else {
                Some(Box::new(parse_cs_for_step(header_parts[2], ctx)?))
            };
            let mut cur = close_p + 1;
            while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                cur += 1;
            }
            let close_body = find_matching_delim(src, cur, b'{', b'}')?;
            let mut body_ctx = ctx.clone();
            let body_stmts = parse_cs_stmt_block(&src[cur + 1..close_body], &mut body_ctx)?;
            out.push(MirStmt::While {
                cond: cond_e,
                step: step_opt,
                body: Box::new(seq_from_vec(body_stmts)),
            });
            pos = close_body + 1;
            continue;
        }

        let semi_rel = find_top_level_semicolon(rem).ok_or_else(|| {
            format!(
                "Missing ';' in C# statement near '{}'",
                prefix_preview(rem, 60)
            )
        })?;
        let stmt_str = rem[..semi_rel].trim();
        let st = parse_cs_simple_stmt(stmt_str, ctx)?;
        ctx.validate_simple_stmt_types(&st)?;
        out.push(st);
        pos += semi_rel + 1;
    }
    Ok(out)
}

fn parse_cs_for_step(step_s: &str, ctx: &mut TargetDecompCtx) -> Result<MirStmt, String> {
    let t = step_s.trim();
    let step_mir = if let Some(inner) = t
        .strip_prefix("((Action)(() => {")
        .and_then(|r| r.strip_suffix("}))()"))
    {
        let mut step_ctx = ctx.clone();
        let stmts = parse_cs_stmt_block(inner.trim(), &mut step_ctx)?;
        seq_from_vec(stmts)
    } else {
        let st = parse_cs_simple_stmt(t, ctx)?;
        if matches!(st, MirStmt::Let { .. }) {
            return Err(
                "CsForStepDeclarationForbidden (CS1525): variable declaration is illegal in C# 13 'for (; cond; <step>)' iterator clause"
                    .to_string(),
            );
        }
        ctx.validate_simple_stmt_types(&st)?;
        st
    };
    if crate::backend::cpp_emitter::mir_step_has_forbidden_ctrl(&step_mir, false) {
        return Err(
            "StepLambdaControlFlowUnsupported: Return/Break/Continue forbidden inside C# 13 for-step"
                .to_string(),
        );
    }
    Ok(step_mir)
}

fn parse_cs_simple_stmt(stmt_s: &str, ctx: &mut TargetDecompCtx) -> Result<MirStmt, String> {
    if stmt_s == "break" {
        return Ok(MirStmt::Break);
    }
    if stmt_s == "continue" {
        return Ok(MirStmt::Continue);
    }
    if stmt_s == "return" {
        return Ok(MirStmt::Return(MirExpr::UnitLit));
    }
    if let Some(ret_e) = stmt_s.strip_prefix("return ") {
        if ctx.cur_ret_ty == MirType::Unit {
            return Err(format!(
                "Cs0127ReturnExprInVoidMethodForbidden: void C# 13 method cannot return expression '{ret_e}'"
            ));
        }
        return Ok(MirStmt::Return(parse_cs_expr(ret_e.trim(), ctx)?));
    }
    if stmt_s.starts_with("Console.WriteLine(")
        && find_matching_delim(stmt_s, "Console.WriteLine".len(), b'(', b')')
            == Ok(stmt_s.len() - 1)
    {
        let p = stmt_s["Console.WriteLine(".len()..stmt_s.len() - 1].trim();
        if p.starts_with("JsRt.FmtNum(")
            && find_matching_delim(p, "JsRt.FmtNum".len(), b'(', b')') == Ok(p.len() - 1)
        {
            let num_arg = &p["JsRt.FmtNum(".len()..p.len() - 1];
            let e = parse_cs_expr(num_arg, ctx)?;
            if ctx.infer_expr_type(&e)? != MirType::Num {
                return Err(format!("Expected MirType::Num in JsRt.FmtNum: '{p}'"));
            }
            return Ok(MirStmt::Print {
                expr: e,
                ty: MirType::Num,
            });
        }
        let bool_sfx = ") ? \"true\" : \"false\")";
        if p.starts_with("((")
            && p.ends_with(bool_sfx)
            && find_matching_delim(p, 0, b'(', b')') == Ok(p.len() - 1)
            && find_matching_delim(p, 1, b'(', b')') == Ok(p.len() - bool_sfx.len())
        {
            let bool_arg = &p[2..p.len() - bool_sfx.len()];
            let e = parse_cs_expr(bool_arg, ctx)?;
            if ctx.infer_expr_type(&e)? != MirType::Bool {
                return Err(format!("Expected MirType::Bool in C# bool print: '{p}'"));
            }
            return Ok(MirStmt::Print {
                expr: e,
                ty: MirType::Bool,
            });
        }
        let e = parse_cs_expr(p, ctx)?;
        let ty = ctx.infer_expr_type(&e)?;
        if ty != MirType::Str {
            return Err(format!(
                "UnformattedCsharpWriteLineNonStringForbidden: expected MirType::Str (or JsRt.FmtNum / bool ternary), got {ty:?} in '{stmt_s}'"
            ));
        }
        return Ok(MirStmt::Print { expr: e, ty });
    }
    if stmt_s.starts_with("JsRt.ArrSet(")
        && find_matching_delim(stmt_s, "JsRt.ArrSet".len(), b'(', b')') == Ok(stmt_s.len() - 1)
    {
        let args_s = &stmt_s["JsRt.ArrSet(".len()..stmt_s.len() - 1];
        let args = split_top_level_delim(args_s, b',');
        if args.len() != 3 {
            return Err(format!("Malformed JsRt.ArrSet: '{stmt_s}'"));
        }
        return Ok(MirStmt::ArraySet {
            array: parse_cs_expr(args[0], ctx)?,
            index: parse_cs_expr(args[1], ctx)?,
            value: parse_cs_expr(args[2], ctx)?,
        });
    }
    if stmt_s == "_ = 0" {
        return Ok(MirStmt::ExprStmt(MirExpr::UnitLit));
    }
    if let Some(disc_e) = stmt_s.strip_prefix("_ = ") {
        let e = parse_cs_expr(disc_e.trim(), ctx)?;
        if ctx.infer_expr_type(&e)? == MirType::Unit {
            return Err(format!(
                "Cs8209DiscardVoidExprForbidden: cannot assign void expression '{disc_e}' to discard '_'"
            ));
        }
        return Ok(MirStmt::ExprStmt(e));
    }
    // `(<arr>).Add(<val>)` or `(<rec>).f_<fld> = <val>` or `(<clo>).Invoke(...)`
    if stmt_s.starts_with('(') {
        let close_p = find_matching_delim(stmt_s, 0, b'(', b')')?;
        let after = &stmt_s[close_p + 1..];
        if after.starts_with(".Add(")
            && find_matching_delim(after, ".Add".len(), b'(', b')') == Ok(after.len() - 1)
        {
            let add_arg = &after[".Add(".len()..after.len() - 1];
            return Ok(MirStmt::ArrayPush {
                array: parse_cs_expr(&stmt_s[1..close_p], ctx)?,
                value: parse_cs_expr(add_arg, ctx)?,
            });
        }
        if let Some(after_f) = after.strip_prefix(".f_") {
            if let Some(eq_rel) = find_top_level_assign_eq(after_f) {
                let fld_san = after_f[..eq_rel].trim();
                let val_s = after_f[eq_rel + 1..].trim();
                let field = unsanitize_ident(fld_san)?;
                let rec_e = parse_cs_expr(&stmt_s[1..close_p], ctx)?;
                let (record_name, fty) = ctx.resolve_record_field(&rec_e, &field)?;
                let lhs_rec_get = MirExpr::RecordGet {
                    record: Box::new(rec_e.clone()),
                    record_name: record_name.clone(),
                    field: field.clone(),
                    field_ty: fty,
                };
                let val_e = if let Some(id_inner) = try_unwrap_cs_jsrt_id(val_s) {
                    let inner_e = parse_cs_expr(id_inner, ctx)?;
                    if inner_e != lhs_rec_get {
                        return Err(format!(
                            "NonCanonicalCsJsRtIdPositionForbidden: 'JsRt.Id(...)' in field assignment must match LHS in '{stmt_s}'"
                        ));
                    }
                    inner_e
                } else {
                    let e = parse_cs_expr(val_s, ctx)?;
                    if lhs_rec_get == e {
                        return Err(format!(
                            "Cs1717SelfAssignmentForbidden: C# 13 self-assignment '{stmt_s}' triggers error CS1717"
                        ));
                    }
                    e
                };
                return Ok(MirStmt::RecordSet {
                    record: rec_e,
                    record_name,
                    field,
                    value: val_e,
                });
            }
        }
        if after.starts_with(".Invoke(") {
            let e = parse_cs_expr(stmt_s, ctx)?;
            if !matches!(e, MirExpr::CallClosure { .. }) {
                return Err(format!(
                    "Cs0201InvalidStatementExpression: expected pure CallClosure statement, got '{stmt_s}'"
                ));
            }
            return Ok(MirStmt::ExprStmt(e));
        }
    }
    if stmt_s.starts_with("fn_") {
        let e = parse_cs_expr(stmt_s, ctx)?;
        if !matches!(e, MirExpr::Call { .. }) {
            return Err(format!(
                "Cs0201InvalidStatementExpression: expected pure Call statement, got '{stmt_s}'"
            ));
        }
        return Ok(MirStmt::ExprStmt(e));
    }
    if let Some(eq_pos) = find_top_level_assign_eq(stmt_s) {
        let lhs = stmt_s[..eq_pos].trim();
        let rhs = stmt_s[eq_pos + 1..].trim();
        if let Some(v_san) = lhs.strip_prefix("v_") {
            if v_san
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                let name = unsanitize_ident(v_san)?;
                let value = if let Some(id_inner) = try_unwrap_cs_jsrt_id(rhs) {
                    let inner_e = parse_cs_expr(id_inner, ctx)?;
                    if !matches!(&inner_e, MirExpr::Var(vn) if vn == &name) {
                        return Err(format!(
                            "NonCanonicalCsJsRtIdPositionForbidden: 'JsRt.Id(...)' in variable assignment must match LHS in '{stmt_s}'"
                        ));
                    }
                    inner_e
                } else {
                    let v = parse_cs_expr(rhs, ctx)?;
                    if matches!(&v, MirExpr::Var(vn) if vn == &name) {
                        return Err(format!(
                            "Cs1717SelfAssignmentForbidden: C# 13 self-assignment '{stmt_s}' triggers error CS1717"
                        ));
                    }
                    v
                };
                let Some(exp_ty) = ctx.local_types.get(&name).cloned() else {
                    return Err(format!("AssignToUndeclaredCsLocal '{name}'"));
                };
                let val_ty = ctx.infer_expr_type(&value)?;
                if val_ty != exp_ty {
                    return Err(format!(
                        "CsAssignTypeMismatch on '{name}': expected {exp_ty:?}, got {val_ty:?}"
                    ));
                }
                return Ok(MirStmt::Assign { name, value });
            }
        }
        let (ty_s, v_sym) = split_type_and_name(lhs)?;
        let v_raw = v_sym
            .strip_prefix("v_")
            .ok_or_else(|| format!("Expected v_ local in C# Let '{stmt_s}'"))?;
        let name = unsanitize_ident(v_raw)?;
        let ty = parse_cs_type(ty_s)?;
        let init = parse_cs_expr(rhs, ctx)?;
        let init_ty = ctx.infer_expr_type(&init)?;
        if init_ty != ty {
            return Err(format!(
                "CsLetTypeMismatch on '{name}': declared {ty:?}, init has {init_ty:?}"
            ));
        }
        if !ctx.fn_used_names.borrow_mut().insert(name.clone()) {
            return Err(format!(
                "DuplicateOrShadowedCsLocalForbidden (CS0128/CS0136) on '{name}'"
            ));
        }
        ctx.local_types.insert(name.clone(), ty.clone());
        return Ok(MirStmt::Let { name, ty, init });
    }
    Err(format!("Unrecognized C# 13 statement: '{stmt_s}'"))
}

fn parse_cs_expr(expr_s: &str, ctx: &TargetDecompCtx) -> Result<MirExpr, String> {
    let s = expr_s.trim();
    if s == "true" {
        return Ok(MirExpr::BoolLit(true));
    }
    if s == "false" {
        return Ok(MirExpr::BoolLit(false));
    }
    if s == "double.NaN" {
        return Ok(MirExpr::NumLit(f64::NAN));
    }
    if s == "double.PositiveInfinity" {
        return Ok(MirExpr::NumLit(f64::INFINITY));
    }
    if s == "double.NegativeInfinity" {
        return Ok(MirExpr::NumLit(f64::NEG_INFINITY));
    }
    if s == "(-0.0)" {
        return Ok(MirExpr::NumLit(-0.0));
    }
    if s.starts_with('"') && find_matching_str_end(s, 0) == Ok(s.len() - 1) {
        return Ok(MirExpr::StrLit(unescape_cs_str(s)?));
    }
    if s.starts_with("((double)(")
        && s.ends_with(").Count)")
        && find_matching_delim(s, 0, b'(', b')') == Ok(s.len() - 1)
        && find_matching_delim(s, "((double)".len(), b'(', b')') == Ok(s.len() - ").Count)".len())
    {
        let arr_inner = &s["((double)(".len()..s.len() - ").Count)".len()];
        return Ok(MirExpr::ArrayLen {
            array: Box::new(parse_cs_expr(arr_inner, ctx)?),
        });
    }
    if s.starts_with("((double)(")
        && s.ends_with(").Length)")
        && find_matching_delim(s, 0, b'(', b')') == Ok(s.len() - 1)
        && find_matching_delim(s, "((double)".len(), b'(', b')') == Ok(s.len() - ").Length)".len())
    {
        let str_inner = &s["((double)(".len()..s.len() - ").Length)".len()];
        return Ok(MirExpr::StrLen {
            str_expr: Box::new(parse_cs_expr(str_inner, ctx)?),
        });
    }
    if s.starts_with("JsRt.Id(") {
        return Err(format!(
            "NonCanonicalCsJsRtIdPositionForbidden: 'JsRt.Id(...)' is only valid on self-assignment or self-comparison RHS, got '{s}'"
        ));
    }
    if s.starts_with("JsRt.BitNot(")
        && find_matching_delim(s, "JsRt.BitNot".len(), b'(', b')') == Ok(s.len() - 1)
    {
        let arg = &s["JsRt.BitNot(".len()..s.len() - 1];
        return Ok(MirExpr::Unary {
            op: UnOp::BitNot,
            expr: Box::new(parse_cs_expr(arg, ctx)?),
        });
    }
    for (prefix, bop) in [
        ("JsRt.StrConcat(", BinOp::StrConcat),
        ("JsRt.BitAnd(", BinOp::BitAnd),
        ("JsRt.BitOr(", BinOp::BitOr),
        ("JsRt.BitXor(", BinOp::BitXor),
        ("JsRt.Shl(", BinOp::Shl),
        ("JsRt.ShrS(", BinOp::ShrSigned),
        ("JsRt.ShrU(", BinOp::ShrUnsigned),
    ] {
        if s.starts_with(prefix)
            && find_matching_delim(s, prefix.len() - 1, b'(', b')') == Ok(s.len() - 1)
        {
            let args_s = &s[prefix.len()..s.len() - 1];
            let args = split_top_level_delim(args_s, b',');
            if args.len() == 2 {
                return Ok(MirExpr::Binary {
                    op: bop,
                    lhs: Box::new(parse_cs_expr(args[0], ctx)?),
                    rhs: Box::new(parse_cs_expr(args[1], ctx)?),
                });
            }
        }
    }

    if s.starts_with("JsRt.ArrGet<") {
        let close_a = find_matching_delim(s, "JsRt.ArrGet".len(), b'<', b'>')?;
        if close_a + 1 < s.len()
            && s.as_bytes()[close_a + 1] == b'('
            && find_matching_delim(s, close_a + 1, b'(', b')') == Ok(s.len() - 1)
        {
            let elem_ty = parse_cs_type(&s["JsRt.ArrGet<".len()..close_a])?;
            let args_s = &s[close_a + 2..s.len() - 1];
            let args = split_top_level_delim(args_s, b',');
            if args.len() != 2 {
                return Err(format!("Expected 2 args in JsRt.ArrGet: '{s}'"));
            }
            return Ok(MirExpr::ArrayGet {
                array: Box::new(parse_cs_expr(args[0], ctx)?),
                index: Box::new(parse_cs_expr(args[1], ctx)?),
                elem_ty,
            });
        }
    }

    // `new List<T> { ... }`
    if s.starts_with("new List<") {
        let close_a = find_matching_delim(s, "new List".len(), b'<', b'>')?;
        if let Some(rel_b) = s[close_a + 1..].find('{') {
            let brace_open = close_a + 1 + rel_b;
            if s[close_a + 1..brace_open].trim().is_empty() {
                let brace_close = find_matching_delim(s, brace_open, b'{', b'}')?;
                if brace_close == s.len() - 1 {
                    let elem_ty = parse_cs_type(&s["new List<".len()..close_a])?;
                    let mut elems = Vec::new();
                    for el in split_top_level_delim(&s[brace_open + 1..brace_close], b',') {
                        elems.push(parse_cs_expr(el, ctx)?);
                    }
                    return Ok(MirExpr::AllocArray { elem_ty, elems });
                }
            }
        }
    }

    // `new Rec_<Name>(...)`
    if let Some(after_new) = s.strip_prefix("new Rec_") {
        if let Some(open_p_rel) = after_new.find('(') {
            let abs_open_p = "new Rec_".len() + open_p_rel;
            if find_matching_delim(s, abs_open_p, b'(', b')') == Ok(s.len() - 1) {
                let record_name = unsanitize_ident(&after_new[..open_p_rel])?;
                let schema = ctx
                    .records
                    .get(&record_name)
                    .ok_or_else(|| format!("Unknown C# record schema '{record_name}'"))?;
                let val_parts = split_top_level_delim(&s[abs_open_p + 1..s.len() - 1], b',');
                if val_parts.len() != schema.len() {
                    return Err(format!(
                        "Field count mismatch in C# AllocRecord '{record_name}'"
                    ));
                }
                let mut fields = Vec::with_capacity(schema.len());
                for ((fname, _), vp) in schema.iter().zip(val_parts.iter()) {
                    fields.push((fname.clone(), parse_cs_expr(vp, ctx)?));
                }
                return Ok(MirExpr::AllocRecord {
                    record_name,
                    fields,
                });
            }
        }
    }

    // MakeClosure: `((Func<CloTy>)(() => { var cap_env = new Rec_...(...); return (CloTy)((...) => fn_...(...)); })).Invoke()`
    if s.starts_with("((Func<")
        && s.ends_with(").Invoke()")
        && find_matching_delim(s, 0, b'(', b')') == Ok(s.len() - ").Invoke()".len())
    {
        let without_invoke = &s[..s.len() - ").Invoke()".len()];
        let outer_cast_close = find_matching_delim(without_invoke, 1, b'(', b')')?;
        let func_ty_s = &without_invoke[2..outer_cast_close]; // `Func<CloTy>`
        let clo_ty_s = func_ty_s
            .strip_prefix("Func<")
            .and_then(|r| r.strip_suffix('>'))
            .ok_or_else(|| format!("Malformed MakeClosure Func wrapper '{s}'"))?;
        let clo_ty = parse_cs_type(clo_ty_s)?;
        let (param_types, ret_type) = match clo_ty.clone() {
            MirType::Closure { params, ret } => (params, *ret),
            _ => unreachable!(),
        };
        let brace_open = without_invoke[outer_cast_close + 1..]
            .find('{')
            .map(|o| outer_cast_close + 1 + o)
            .ok_or_else(|| "Missing '{' in C# MakeClosure".to_string())?;
        if without_invoke[outer_cast_close + 1..brace_open].trim() != "(() =>" {
            return Err(format!("NonCanonicalCsharpMakeClosureOuterHeader in '{s}'"));
        }
        let brace_close = find_matching_delim(without_invoke, brace_open, b'{', b'}')?;
        if without_invoke[brace_close + 1..].trim() != ")" {
            return Err(format!("Trailing tokens in C# MakeClosure '{s}'"));
        }
        let stmts_in_lam =
            split_top_level_delim(&without_invoke[brace_open + 1..brace_close], b';');
        if stmts_in_lam.len() != 3 || !stmts_in_lam[2].is_empty() {
            return Err(format!("Malformed C# MakeClosure body '{s}'"));
        }
        let env_new_s = stmts_in_lam[0]
            .strip_prefix("var cap_env =")
            .ok_or_else(|| "Missing 'var cap_env =' in C# MakeClosure".to_string())?
            .trim();
        let env_alloc = parse_cs_expr(env_new_s, ctx)?;
        let (env_record, captures) = match env_alloc {
            MirExpr::AllocRecord {
                record_name,
                fields,
            } => (record_name, fields),
            other => return Err(format!("Expected AllocRecord in C# cap_env, got {other:?}")),
        };
        let ret_lam_s = stmts_in_lam[1]
            .trim()
            .strip_prefix("return ")
            .ok_or_else(|| "Missing 'return ' in C# MakeClosure".to_string())?
            .trim();
        if !ret_lam_s.starts_with('(') {
            return Err(format!(
                "Expected cast '(' in C# MakeClosure return '{ret_lam_s}'"
            ));
        }
        let cast_close = find_matching_delim(ret_lam_s, 0, b'(', b')')?;
        if parse_cs_type(&ret_lam_s[1..cast_close])? != clo_ty {
            return Err(format!(
                "Mismatched C# MakeClosure return cast in '{ret_lam_s}'"
            ));
        }
        let lam_wrapped = ret_lam_s[cast_close + 1..].trim();
        let lam_inner = if is_enclosed_in_parens(lam_wrapped) {
            lam_wrapped[1..lam_wrapped.len() - 1].trim()
        } else {
            return Err(format!(
                "Expected parenthesized inner lambda in C# MakeClosure '{ret_lam_s}'"
            ));
        };
        if !lam_inner.starts_with('(') {
            return Err(format!(
                "Missing inner lambda '(' in C# MakeClosure '{lam_inner}'"
            ));
        }
        let p_close = find_matching_delim(lam_inner, 0, b'(', b')')?;
        let raw_cs_params = split_top_level_type_list(&lam_inner[1..p_close]);
        if raw_cs_params.len() != param_types.len() {
            return Err(format!(
                "MakeClosureParamArityMismatch in C#: expected {}, got {}",
                param_types.len(),
                raw_cs_params.len()
            ));
        }
        let mut cs_param_names = Vec::with_capacity(param_types.len());
        for (idx, (rp, exp_pty)) in raw_cs_params.iter().zip(param_types.iter()).enumerate() {
            let (pty_s, pn) = split_type_and_name(rp)?;
            let actual_pty = parse_cs_type(pty_s)?;
            if &actual_pty != exp_pty {
                return Err(format!(
                    "MakeClosureLambdaParamTypeMismatch in C#: expected {exp_pty:?}, got {actual_pty:?} in '{rp}'"
                ));
            }
            let exp_pn = format!("a_{idx}");
            if pn != exp_pn {
                return Err(format!(
                    "NonCanonicalCsMakeClosureParamName: expected '{exp_pn}', got '{pn}'"
                ));
            }
            cs_param_names.push(pn.to_string());
        }
        let after_params = lam_inner[p_close + 1..].trim();
        let call_part = after_params
            .strip_prefix("=>")
            .ok_or_else(|| format!("Missing '=>' in C# MakeClosure '{lam_inner}'"))?
            .trim();
        let fn_open = call_part
            .find('(')
            .ok_or_else(|| format!("Malformed C# closure forward call '{ret_lam_s}'"))?;
        if find_matching_delim(call_part, fn_open, b'(', b')') != Ok(call_part.len() - 1) {
            return Err(format!("Malformed C# closure forward parens '{call_part}'"));
        }
        let fn_san = call_part[..fn_open]
            .strip_prefix("fn_")
            .ok_or_else(|| "Expected fn_ in C# closure forward call".to_string())?;
        let func_name = unsanitize_ident(fn_san)?;
        let fwd_args = split_top_level_delim(&call_part[fn_open + 1..call_part.len() - 1], b',');
        let mut expected_fwd = vec!["cap_env".to_string()];
        expected_fwd.extend(cs_param_names);
        if fwd_args != expected_fwd {
            return Err(format!(
                "NonCanonicalCsMakeClosureForwardArgs: got {fwd_args:?}, expected {expected_fwd:?}"
            ));
        }
        return Ok(MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        });
    }

    // Direct call `fn_<name>(...)`
    if let Some(after_fn) = s.strip_prefix("fn_") {
        if let Some(open_p_rel) = after_fn.find('(') {
            let cand_ident = &after_fn[..open_p_rel];
            if cand_ident
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && find_matching_delim(s, 3 + open_p_rel, b'(', b')') == Ok(s.len() - 1)
            {
                let callee = unsanitize_ident(cand_ident)?;
                let args_s = &s[3 + open_p_rel + 1..s.len() - 1];
                let mut args = Vec::new();
                for a in split_top_level_delim(args_s, b',') {
                    args.push(parse_cs_expr(a, ctx)?);
                }
                return Ok(MirExpr::Call { callee, args });
            }
        }
    }

    // Local variable `v_<name>`
    if let Some(v_san) = s.strip_prefix("v_") {
        if !v_san.is_empty()
            && v_san
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            let raw_name = unsanitize_ident(v_san)?;
            return Ok(MirExpr::Var(ctx.resolve_local_name(&raw_name)));
        }
    }

    // Postfix forms starting with `(<inner>)...`:
    //   1. RecordGet: `(<rec>).f_<field>`
    //   2. CallClosure: `(<clo>).Invoke(<args>)`
    if s.starts_with('(') {
        let first_close = find_matching_delim(s, 0, b'(', b')')?;
        if first_close + 1 < s.len() {
            let suffix = &s[first_close + 1..];
            if let Some(f_san) = suffix.strip_prefix(".f_") {
                if !f_san.is_empty()
                    && f_san
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    let rec_e = parse_cs_expr(&s[1..first_close], ctx)?;
                    let field = unsanitize_ident(f_san)?;
                    let (record_name, field_ty) = ctx.resolve_record_field(&rec_e, &field)?;
                    return Ok(MirExpr::RecordGet {
                        record: Box::new(rec_e),
                        record_name,
                        field,
                        field_ty,
                    });
                }
            }
            if suffix.starts_with(".Invoke(")
                && find_matching_delim(suffix, ".Invoke".len(), b'(', b')') == Ok(suffix.len() - 1)
            {
                let args_s = &suffix[".Invoke(".len()..suffix.len() - 1];
                let clo_e = parse_cs_expr(&s[1..first_close], ctx)?;
                let clo_ty = ctx.infer_expr_type(&clo_e)?;
                let ret_type = match clo_ty {
                    MirType::Closure { ret, .. } => *ret,
                    other => {
                        return Err(format!("Expected Closure in C# CallClosure, got {other:?}"))
                    }
                };
                let mut args = Vec::new();
                for a in split_top_level_delim(args_s, b',') {
                    args.push(parse_cs_expr(a, ctx)?);
                }
                return Ok(MirExpr::CallClosure {
                    closure: Box::new(clo_e),
                    args,
                    ret_type,
                });
            }
        }
    }

    if is_enclosed_in_parens(s) {
        let inner = s[1..s.len() - 1].trim();
        if let Some(n) = parse_cs_double_lit(inner) {
            return Ok(MirExpr::NumLit(n));
        }
        if let Some(neg_sub) = inner.strip_prefix("-(").and_then(|r| r.strip_suffix(')')) {
            if is_enclosed_in_parens(&inner[1..]) {
                return Ok(MirExpr::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(parse_cs_expr(neg_sub, ctx)?),
                });
            }
        }
        if let Some(not_sub) = inner.strip_prefix("!(").and_then(|r| r.strip_suffix(')')) {
            if is_enclosed_in_parens(&inner[1..]) {
                return Ok(MirExpr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(parse_cs_expr(not_sub, ctx)?),
                });
            }
        }
        if let Some((q_idx, c_idx)) = find_top_level_ternary(inner) {
            let cond_e = unwrap_one_paren_and_parse_cs(inner[..q_idx].trim(), ctx)?;
            if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
                return Err("NonBoolTernaryCondRefusedInCsharpDecompiler".to_string());
            }
            let then_e = unwrap_one_paren_and_parse_cs(inner[q_idx + 1..c_idx].trim(), ctx)?;
            let else_e = unwrap_one_paren_and_parse_cs(inner[c_idx + 1..].trim(), ctx)?;
            if ctx.infer_expr_type(&then_e).ok() == Some(MirType::Unit)
                || ctx.infer_expr_type(&else_e).ok() == Some(MirType::Unit)
            {
                return Err("VoidTernaryRefusedInCsharpDecompiler".to_string());
            }
            return Ok(MirExpr::Ternary {
                cond: Box::new(cond_e),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            });
        }
        if let Some((lhs_s, op_s, rhs_s)) = find_top_level_binop(inner, true) {
            let is_cmp_op = matches!(op_s, "==" | "!=" | "<" | "<=" | ">" | ">=");
            let lhs_e = unwrap_one_paren_and_parse_cs(lhs_s, ctx)?;
            let is_self_cmp_pair = |a: &MirExpr, b: &MirExpr| -> bool {
                (a == b
                    && (matches!(a, MirExpr::Var(_) | MirExpr::RecordGet { .. })
                        || matches!(a, MirExpr::NumLit(n) if n.is_infinite())))
                    || matches!((a, b), (MirExpr::NumLit(x), MirExpr::NumLit(y)) if x.is_nan() && y.is_nan())
            };
            let (rhs_e, rhs_had_id) = if is_cmp_op {
                if let Some(id_inner) = try_unwrap_cs_jsrt_id(rhs_s) {
                    let re = parse_cs_expr(id_inner, ctx)?;
                    if !is_self_cmp_pair(&lhs_e, &re) {
                        return Err(format!(
                            "NonCanonicalCsJsRtIdPositionForbidden: 'JsRt.Id(...)' RHS does not match LHS in '{inner}'"
                        ));
                    }
                    (re, true)
                } else {
                    (unwrap_one_paren_and_parse_cs(rhs_s, ctx)?, false)
                }
            } else {
                (unwrap_one_paren_and_parse_cs(rhs_s, ctx)?, false)
            };
            let bop = match op_s {
                "+" if ctx.infer_expr_type(&lhs_e).ok() == Some(MirType::Str) => BinOp::StrConcat,
                "+" => BinOp::Add,
                "-" => BinOp::Sub,
                "*" => BinOp::Mul,
                "/" => BinOp::Div,
                "%" => BinOp::Rem,
                "==" => BinOp::Eq,
                "!=" => BinOp::Ne,
                "<" => BinOp::Lt,
                "<=" => BinOp::Le,
                ">" => BinOp::Gt,
                ">=" => BinOp::Ge,
                "&&" => BinOp::And,
                "||" => BinOp::Or,
                other => return Err(format!("Unsupported C# binary op '{other}'")),
            };
            if is_cmp_op && is_self_cmp_pair(&lhs_e, &rhs_e) && !rhs_had_id {
                return Err(format!(
                    "Cs1718SelfComparisonForbidden: C# 13 self-comparison '{inner}' triggers error CS1718"
                ));
            }
            let bin_e = MirExpr::Binary {
                op: bop,
                lhs: Box::new(lhs_e),
                rhs: Box::new(rhs_e),
            };
            let _ = ctx.infer_expr_type(&bin_e)?;
            return Ok(bin_e);
        }
        return parse_cs_expr(inner, ctx);
    }

    if let Some(n) = parse_cs_double_lit(s) {
        return Ok(MirExpr::NumLit(n));
    }
    if let Some(neg_sub) = s.strip_prefix("-(").and_then(|r| r.strip_suffix(')')) {
        if is_enclosed_in_parens(&s[1..]) {
            return Ok(MirExpr::Unary {
                op: UnOp::Neg,
                expr: Box::new(parse_cs_expr(neg_sub, ctx)?),
            });
        }
    }
    if let Some(not_sub) = s.strip_prefix("!(").and_then(|r| r.strip_suffix(')')) {
        if is_enclosed_in_parens(&s[1..]) {
            return Ok(MirExpr::Unary {
                op: UnOp::Not,
                expr: Box::new(parse_cs_expr(not_sub, ctx)?),
            });
        }
    }
    if let Some((q_idx, c_idx)) = find_top_level_ternary(s) {
        let cond_e = unwrap_one_paren_and_parse_cs(s[..q_idx].trim(), ctx)?;
        if ctx.infer_expr_type(&cond_e)? != MirType::Bool {
            return Err("NonBoolTernaryCondRefusedInCsharpDecompiler".to_string());
        }
        let then_e = unwrap_one_paren_and_parse_cs(s[q_idx + 1..c_idx].trim(), ctx)?;
        let else_e = unwrap_one_paren_and_parse_cs(s[c_idx + 1..].trim(), ctx)?;
        if ctx.infer_expr_type(&then_e).ok() == Some(MirType::Unit)
            || ctx.infer_expr_type(&else_e).ok() == Some(MirType::Unit)
        {
            return Err("VoidTernaryRefusedInCsharpDecompiler".to_string());
        }
        return Ok(MirExpr::Ternary {
            cond: Box::new(cond_e),
            then_e: Box::new(then_e),
            else_e: Box::new(else_e),
        });
    }
    if let Some((lhs_s, op_s, rhs_s)) = find_top_level_binop(s, true) {
        let is_cmp_op = matches!(op_s, "==" | "!=" | "<" | "<=" | ">" | ">=");
        let lhs_e = unwrap_one_paren_and_parse_cs(lhs_s, ctx)?;
        let is_self_cmp_pair = |a: &MirExpr, b: &MirExpr| -> bool {
            (a == b
                && (matches!(a, MirExpr::Var(_) | MirExpr::RecordGet { .. })
                    || matches!(a, MirExpr::NumLit(n) if n.is_infinite())))
                || matches!((a, b), (MirExpr::NumLit(x), MirExpr::NumLit(y)) if x.is_nan() && y.is_nan())
        };
        let (rhs_e, rhs_had_id) = if is_cmp_op {
            if let Some(id_inner) = try_unwrap_cs_jsrt_id(rhs_s) {
                let re = parse_cs_expr(id_inner, ctx)?;
                if !is_self_cmp_pair(&lhs_e, &re) {
                    return Err(format!(
                        "NonCanonicalCsJsRtIdPositionForbidden: 'JsRt.Id(...)' RHS does not match LHS in '{s}'"
                    ));
                }
                (re, true)
            } else {
                (unwrap_one_paren_and_parse_cs(rhs_s, ctx)?, false)
            }
        } else {
            (unwrap_one_paren_and_parse_cs(rhs_s, ctx)?, false)
        };
        let bop = match op_s {
            "+" if ctx.infer_expr_type(&lhs_e).ok() == Some(MirType::Str) => BinOp::StrConcat,
            "+" => BinOp::Add,
            "-" => BinOp::Sub,
            "*" => BinOp::Mul,
            "/" => BinOp::Div,
            "%" => BinOp::Rem,
            "==" => BinOp::Eq,
            "!=" => BinOp::Ne,
            "<" => BinOp::Lt,
            "<=" => BinOp::Le,
            ">" => BinOp::Gt,
            ">=" => BinOp::Ge,
            "&&" => BinOp::And,
            "||" => BinOp::Or,
            other => return Err(format!("Unsupported C# binary op '{other}'")),
        };
        if is_cmp_op && is_self_cmp_pair(&lhs_e, &rhs_e) && !rhs_had_id {
            return Err(format!(
                "Cs1718SelfComparisonForbidden: C# 13 self-comparison '{s}' triggers error CS1718"
            ));
        }
        let bin_e = MirExpr::Binary {
            op: bop,
            lhs: Box::new(lhs_e),
            rhs: Box::new(rhs_e),
        };
        let _ = ctx.infer_expr_type(&bin_e)?;
        return Ok(bin_e);
    }

    Err(format!("Unrecognized C# 13 expression: '{s}'"))
}

fn unwrap_one_paren_and_parse_cs(s: &str, ctx: &TargetDecompCtx) -> Result<MirExpr, String> {
    let t = s.trim();
    if is_enclosed_in_parens(t) {
        parse_cs_expr(&t[1..t.len() - 1], ctx)
    } else {
        parse_cs_expr(t, ctx)
    }
}

// ============================================================================
// 7. Direct Target `paste-back` Decompilation (`C++20 / C# 13 -> Typed JS`)
// ============================================================================

fn unreserve_rec_name(name: &str) -> String {
    let base = if let Some(rest) = name.strip_prefix("Cell_") {
        format!("RtCell_{rest}")
    } else if let Some(rest) = name.strip_prefix("Env_") {
        format!("RtEnv_{rest}")
    } else if let Some(rest) = name.strip_prefix("AnonRec_") {
        format!("RtAnonRec_{rest}")
    } else if let Some(rest) = name.strip_prefix("RecOrd_") {
        format!("RtRecOrd_{rest}")
    } else if let Some(rest) = name.strip_prefix("CondPack_") {
        format!("RtCondPack_{rest}")
    } else if let Some(rest) = name.strip_prefix("__") {
        format!("RtInternal_{rest}")
    } else {
        name.to_string()
    };
    if is_js_keyword_or_reserved_ident(&base) {
        format!("RtRec_{base}")
    } else {
        base
    }
}

fn is_compiler_reserved_rec_name(name: &str) -> bool {
    name.starts_with("Cell_")
        || name.starts_with("Env_")
        || name.starts_with("AnonRec_")
        || name.starts_with("RecOrd_")
        || name.starts_with("CondPack_")
        || name.starts_with("__")
}

fn is_compiler_reserved_fn_name(name: &str) -> bool {
    name == "console"
        || name == "__env"
        || name == "NaN"
        || name == "Infinity"
        || name.starts_with("closure_fn_")
        || name.starts_with("fnwrap_")
        || name.starts_with("rec_ord_fn_")
        || name.starts_with("__babel_")
        || name.starts_with("__")
}

fn is_valid_js_ascii_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_' || first == b'$') {
        return false;
    }
    bytes[1..]
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
}

fn is_js_keyword_or_reserved_ident(s: &str) -> bool {
    !is_valid_js_ascii_ident(s)
        || matches!(
            s,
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
                | "type"
                | "number"
                | "boolean"
                | "string"
                | "void"
                | "Array"
                | "console"
                | "__env"
                | "NaN"
                | "Infinity"
                | "eval"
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
                | "arguments"
                | "Function"
                | "Proxy"
                | "Reflect"
                | "WeakRef"
                | "FinalizationRegistry"
                | "SharedArrayBuffer"
                | "Atomics"
                | "Promise"
                | "implements"
                | "interface"
                | "package"
                | "private"
                | "protected"
                | "public"
                | "static"
        )
        || is_compiler_reserved_rec_name(s)
        || is_compiler_reserved_fn_name(s)
}

fn unreserve_fn_or_var_name(name: &str) -> String {
    if name == "__env" {
        "rt_env".to_string()
    } else if name == "console" {
        "rt_console".to_string()
    } else if name == "NaN" {
        "rt_NaN".to_string()
    } else if name == "Infinity" {
        "rt_Infinity".to_string()
    } else if let Some(rest) = name.strip_prefix("closure_fn_") {
        format!("rt_closure_fn_{rest}")
    } else if let Some(rest) = name.strip_prefix("fnwrap_") {
        format!("rt_fnwrap_{rest}")
    } else if let Some(rest) = name.strip_prefix("rec_ord_fn_") {
        format!("rt_rec_ord_fn_{rest}")
    } else if let Some(rest) = name.strip_prefix("__babel_") {
        format!("rt_babel_{rest}")
    } else if let Some(rest) = name.strip_prefix("__") {
        format!("rt_internal_{rest}")
    } else {
        name.to_string()
    }
}

/// Strip compiler-generated `p_<name>`, `cp_<name>`, or `v_<name>_<digits>` wrappers to recover
/// clean, fixed-point-idempotent local JavaScript identifiers.
fn strip_mir_local_stem(raw: &str, is_param: bool) -> String {
    let base = if is_param {
        if let Some(r) = raw.strip_prefix("cp_") {
            r
        } else if let Some(r) = raw.strip_prefix("p_") {
            r
        } else {
            raw
        }
    } else if let Some(after_v) = raw.strip_prefix("v_") {
        if let Some((stem, digits)) = after_v.rsplit_once('_') {
            if !stem.is_empty() && !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
            {
                stem
            } else {
                after_v
            }
        } else {
            after_v
        }
    } else if let Some((stem, digits)) = raw.rsplit_once('_') {
        if (stem.starts_with("cell_")
            || stem.starts_with("cpcell_")
            || stem.starts_with("for_hold_")
            || stem.starts_with("iter_")
            || stem.starts_with("cond_iter_")
            || stem.starts_with("step_iter_"))
            && !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit())
        {
            stem
        } else {
            raw
        }
    } else {
        raw
    };
    let candidate = unreserve_fn_or_var_name(base);
    if candidate.is_empty() || is_js_keyword_or_reserved_ident(&candidate) {
        format!("loc_{}", unreserve_fn_or_var_name(raw))
    } else {
        candidate
    }
}

fn alloc_unique_js_ident(stem: &str, used: &mut BTreeSet<String>) -> String {
    if !used.contains(stem) && !is_js_keyword_or_reserved_ident(stem) {
        used.insert(stem.to_string());
        return stem.to_string();
    }
    let mut idx = 1usize;
    loop {
        let cand = format!("{stem}_{idx}");
        if !used.contains(&cand) && !is_js_keyword_or_reserved_ident(&cand) {
            used.insert(cand.clone());
            return cand;
        }
        idx += 1;
    }
}

fn emit_mir_type_as_js(ty: &MirType, rec_name_map: &HashMap<String, String>) -> String {
    match ty {
        MirType::Num => "number".to_string(),
        MirType::Bool => "boolean".to_string(),
        MirType::Str => "string".to_string(),
        MirType::Unit => "void".to_string(),
        MirType::Array(elem) => format!("Array<{}>", emit_mir_type_as_js(elem, rec_name_map)),
        MirType::Record(r) => rec_name_map
            .get(r)
            .cloned()
            .unwrap_or_else(|| unreserve_rec_name(r)),
        MirType::Closure { params, ret } => {
            let ps: Vec<String> = params
                .iter()
                .enumerate()
                .map(|(i, p)| format!("a{i}: {}", emit_mir_type_as_js(p, rec_name_map)))
                .collect();
            format!(
                "({}) => {}",
                ps.join(", "),
                emit_mir_type_as_js(ret, rec_name_map)
            )
        }
    }
}

fn format_nonneg_num_as_js(abs_n: f64) -> String {
    crate::ir::fmt_js_num(abs_n)
}

struct JsDecompEnv<'a> {
    rec_field_types: &'a HashMap<(String, String), MirType>,
    rec_name_map: &'a HashMap<String, String>,
    field_name_map: &'a HashMap<(String, String), String>,
    fn_name_map: &'a HashMap<String, String>,
    fn_sigs: &'a HashMap<String, (Vec<MirType>, MirType)>,
    /// Functions eligible for inline arrow/fnwrap reconstruction (`func_name -> &MirFunction`).
    unlifted_closures: &'a HashMap<String, &'a MirFunction>,
    /// Variables reassigned via `MirStmt::Assign` inside the currently-emitted MIR function/closure.
    assigned_in_cur_fn: &'a BTreeSet<String>,
}

fn is_forbidden_js_record_field(name: &str) -> bool {
    name == "__proto__" || name.starts_with("__") || is_js_keyword_or_reserved_ident(name)
}

fn unreserve_record_field_base(name: &str) -> String {
    if name == "__proto__" {
        "fld_proto".to_string()
    } else if let Some(rest) = name.strip_prefix("__") {
        format!("fld_{rest}")
    } else {
        format!("fld_{name}")
    }
}

fn resolve_js_field_name(
    field_name_map: &HashMap<(String, String), String>,
    rec_name: &str,
    field: &str,
) -> String {
    field_name_map
        .get(&(rec_name.to_string(), field.to_string()))
        .cloned()
        .unwrap_or_else(|| field.to_string())
}

fn check_fnwrap_target(func: &MirFunction) -> Option<String> {
    if func.params.first().map(|(n, _)| n.as_str()) != Some("__env") {
        return None;
    }
    if let MirStmt::Return(MirExpr::Call { callee, args }) = &func.body {
        if args.len() + 1 == func.params.len()
            && args
                .iter()
                .zip(func.params.iter().skip(1))
                .all(|(a, (pn, _))| matches!(a, MirExpr::Var(v) if v == pn))
        {
            return Some(callee.clone());
        }
    }
    None
}

fn collect_direct_calls_and_make_closures_expr(
    e: &MirExpr,
    direct_calls: &mut BTreeSet<String>,
    make_closure_counts: &mut HashMap<String, usize>,
    non_var_capture_fns: &mut BTreeSet<String>,
    referenced_recs: &mut BTreeSet<String>,
    in_unlifted_fn: Option<&str>,
    assigned_in_fn: &BTreeSet<String>,
) {
    match e {
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {}
        MirExpr::Var(_) => {}
        MirExpr::Unary { expr: inner, .. } => collect_direct_calls_and_make_closures_expr(
            inner,
            direct_calls,
            make_closure_counts,
            non_var_capture_fns,
            referenced_recs,
            in_unlifted_fn,
            assigned_in_fn,
        ),
        MirExpr::Binary { lhs, rhs, .. } => {
            collect_direct_calls_and_make_closures_expr(
                lhs,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            collect_direct_calls_and_make_closures_expr(
                rhs,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            for sub in [cond, then_e, else_e] {
                collect_direct_calls_and_make_closures_expr(
                    sub,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirExpr::Call { callee, args } => {
            direct_calls.insert(callee.clone());
            for a in args {
                collect_direct_calls_and_make_closures_expr(
                    a,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirExpr::MakeClosure {
            func_name,
            captures,
            ..
        } => {
            *make_closure_counts.entry(func_name.clone()).or_insert(0) += 1;
            if captures.iter().any(|(_, ce)| match ce {
                MirExpr::Var(v) => assigned_in_fn.contains(v),
                _ => true,
            }) {
                non_var_capture_fns.insert(func_name.clone());
            }
            for (_, ce) in captures {
                collect_direct_calls_and_make_closures_expr(
                    ce,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirExpr::CallClosure { closure, args, .. } => {
            collect_direct_calls_and_make_closures_expr(
                closure,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            for a in args {
                collect_direct_calls_and_make_closures_expr(
                    a,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirExpr::AllocArray { elem_ty, elems } => {
            collect_mir_type_recs(elem_ty, referenced_recs);
            for x in elems {
                collect_direct_calls_and_make_closures_expr(
                    x,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => {
            collect_mir_type_recs(elem_ty, referenced_recs);
            collect_direct_calls_and_make_closures_expr(
                array,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            collect_direct_calls_and_make_closures_expr(
                index,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
        MirExpr::ArrayLen { array } => collect_direct_calls_and_make_closures_expr(
            array,
            direct_calls,
            make_closure_counts,
            non_var_capture_fns,
            referenced_recs,
            in_unlifted_fn,
            assigned_in_fn,
        ),
        MirExpr::StrLen { str_expr } => collect_direct_calls_and_make_closures_expr(
            str_expr,
            direct_calls,
            make_closure_counts,
            non_var_capture_fns,
            referenced_recs,
            in_unlifted_fn,
            assigned_in_fn,
        ),
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => {
            referenced_recs.insert(record_name.clone());
            for (_, v) in fields {
                collect_direct_calls_and_make_closures_expr(
                    v,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirExpr::RecordGet {
            record,
            record_name,
            field_ty,
            ..
        } => {
            if !(in_unlifted_fn.is_some()
                && matches!(record.as_ref(), MirExpr::Var(v) if v == "__env"))
            {
                referenced_recs.insert(record_name.clone());
            }
            collect_mir_type_recs(field_ty, referenced_recs);
            collect_direct_calls_and_make_closures_expr(
                record,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
    }
}

fn collect_mir_type_recs(ty: &MirType, out: &mut BTreeSet<String>) {
    match ty {
        MirType::Record(r) => {
            out.insert(r.clone());
        }
        MirType::Array(inner) => collect_mir_type_recs(inner, out),
        MirType::Closure { params, ret } => {
            for p in params {
                collect_mir_type_recs(p, out);
            }
            collect_mir_type_recs(ret, out);
        }
        MirType::Num | MirType::Bool | MirType::Str | MirType::Unit => {}
    }
}

fn collect_stmt_refs(
    s: &MirStmt,
    direct_calls: &mut BTreeSet<String>,
    make_closure_counts: &mut HashMap<String, usize>,
    non_var_capture_fns: &mut BTreeSet<String>,
    referenced_recs: &mut BTreeSet<String>,
    in_unlifted_fn: Option<&str>,
    assigned_in_fn: &BTreeSet<String>,
) {
    match s {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => {}
        MirStmt::Let { ty, init, .. } => {
            if !(in_unlifted_fn.is_some()
                && matches!(init, MirExpr::RecordGet { record, .. } if matches!(record.as_ref(), MirExpr::Var(v) if v == "__env")))
            {
                collect_mir_type_recs(ty, referenced_recs);
            }
            collect_direct_calls_and_make_closures_expr(
                init,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
        MirStmt::Assign { value, .. }
        | MirStmt::Print { expr: value, .. }
        | MirStmt::ExprStmt(value)
        | MirStmt::Return(value) => {
            collect_direct_calls_and_make_closures_expr(
                value,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            for e in [array, index, value] {
                collect_direct_calls_and_make_closures_expr(
                    e,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirStmt::ArrayPush { array, value }
        | MirStmt::RecordSet {
            record: array,
            value,
            ..
        } => {
            for e in [array, value] {
                collect_direct_calls_and_make_closures_expr(
                    e,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
        }
        MirStmt::Seq(a, b) => {
            collect_stmt_refs(
                a,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            collect_stmt_refs(
                b,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            collect_direct_calls_and_make_closures_expr(
                cond,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            collect_stmt_refs(
                then_s,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            collect_stmt_refs(
                else_s,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
        MirStmt::While { cond, step, body } => {
            collect_direct_calls_and_make_closures_expr(
                cond,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
            if let Some(st) = step.as_deref() {
                collect_stmt_refs(
                    st,
                    direct_calls,
                    make_closure_counts,
                    non_var_capture_fns,
                    referenced_recs,
                    in_unlifted_fn,
                    assigned_in_fn,
                );
            }
            collect_stmt_refs(
                body,
                direct_calls,
                make_closure_counts,
                non_var_capture_fns,
                referenced_recs,
                in_unlifted_fn,
                assigned_in_fn,
            );
        }
    }
}

fn emit_mir_expr_as_js(
    e: &MirExpr,
    env: &JsDecompEnv<'_>,
    var_map: &HashMap<String, String>,
    env_cap_map: &HashMap<String, String>,
    used_names: &mut BTreeSet<String>,
) -> String {
    emit_mir_expr_as_js_hinted(e, env, var_map, env_cap_map, used_names, None)
}

fn emit_mir_expr_as_js_hinted(
    e: &MirExpr,
    env: &JsDecompEnv<'_>,
    var_map: &HashMap<String, String>,
    env_cap_map: &HashMap<String, String>,
    used_names: &mut BTreeSet<String>,
    expected_rec: Option<&str>,
) -> String {
    match e {
        MirExpr::NumLit(n) => {
            if n.is_nan() {
                "NaN".to_string()
            } else if n.is_infinite() {
                if n.is_sign_positive() {
                    "Infinity".to_string()
                } else {
                    "(-(Infinity))".to_string()
                }
            } else if n.is_sign_negative() {
                format!("(-({}))", format_nonneg_num_as_js(-*n))
            } else {
                format_nonneg_num_as_js(*n)
            }
        }
        MirExpr::BoolLit(b) => b.to_string(),
        MirExpr::StrLit(s) => {
            let mut lit = String::with_capacity(s.len() + 2);
            lit.push('"');
            for ch in s.chars() {
                match ch {
                    '"' => lit.push_str("\\\""),
                    '\\' => lit.push_str("\\\\"),
                    '\n' => lit.push_str("\\n"),
                    '\r' => lit.push_str("\\r"),
                    '\t' => lit.push_str("\\t"),
                    c if (c as u32) < 0x20
                        || (0x7F..=0x9F).contains(&(c as u32))
                        || babel_js_roundtrip_verify::invisible::is_trojan_bidi_or_invisible_format(
                            c,
                        )
                        || babel_js_roundtrip_verify::invisible::is_private_use_codepoint(c)
                        || (0xE0000..=0xE007F).contains(&(c as u32)) =>
                    {
                        let cp = c as u32;
                        if cp <= 0xFFFF {
                            let _ = write!(lit, "\\u{cp:04x}");
                        } else {
                            let _ = write!(lit, "\\u{{{cp:x}}}");
                        }
                    }
                    c => lit.push(c),
                }
            }
            lit.push('"');
            lit
        }
        MirExpr::UnitLit => "0".to_string(),
        MirExpr::Var(v) => var_map
            .get(v)
            .cloned()
            .unwrap_or_else(|| unreserve_fn_or_var_name(v)),
        MirExpr::Unary { op, expr: inner } => {
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::BitNot => "~",
            };
            format!(
                "({sym}({}))",
                emit_mir_expr_as_js(inner, env, var_map, env_cap_map, used_names)
            )
        }
        MirExpr::Binary { op, lhs, rhs } => {
            let sym = match op {
                BinOp::Add | BinOp::StrConcat => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::Eq => "===",
                BinOp::Ne => "!==",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::Shl => "<<",
                BinOp::ShrSigned => ">>",
                BinOp::ShrUnsigned => ">>>",
            };
            let lhs_s = emit_mir_expr_as_js(lhs, env, var_map, env_cap_map, used_names);
            let rhs_s = emit_mir_expr_as_js(rhs, env, var_map, env_cap_map, used_names);
            format!("(({lhs_s}) {sym} ({rhs_s}))")
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            let cs = emit_mir_expr_as_js(cond, env, var_map, env_cap_map, used_names);
            let ts = emit_mir_expr_as_js_hinted(
                then_e,
                env,
                var_map,
                env_cap_map,
                used_names,
                expected_rec,
            );
            let es = emit_mir_expr_as_js_hinted(
                else_e,
                env,
                var_map,
                env_cap_map,
                used_names,
                expected_rec,
            );
            format!("(({cs}) ? ({ts}) : ({es}))")
        }
        MirExpr::Call { callee, args } => {
            let param_tys = env.fn_sigs.get(callee).map(|(ps, _)| ps.as_slice());
            let mut a = Vec::with_capacity(args.len());
            for (idx, x) in args.iter().enumerate() {
                let arg_rec = match param_tys.and_then(|ps| ps.get(idx)) {
                    Some(MirType::Record(r)) => Some(r.as_str()),
                    _ => None,
                };
                a.push(emit_mir_expr_as_js_hinted(
                    x,
                    env,
                    var_map,
                    env_cap_map,
                    used_names,
                    arg_rec,
                ));
            }
            let js_callee = env
                .fn_name_map
                .get(callee)
                .cloned()
                .unwrap_or_else(|| unreserve_fn_or_var_name(callee));
            format!("{js_callee}({})", a.join(", "))
        }
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => {
            if let Some(clo_fn) = env.unlifted_closures.get(func_name).copied() {
                if captures.is_empty() {
                    if let Some(wrapped_callee) = check_fnwrap_target(clo_fn) {
                        let js_callee = env
                            .fn_name_map
                            .get(&wrapped_callee)
                            .cloned()
                            .unwrap_or_else(|| unreserve_fn_or_var_name(&wrapped_callee));
                        if !var_map.values().any(|v| v == &js_callee) {
                            return js_callee;
                        }
                    }
                }
                let mut inner_var_map = var_map.clone();
                let mut inner_cap_map = HashMap::new();
                for (cap_f, cap_e) in captures {
                    if let MirExpr::Var(outer_mir_v) = cap_e {
                        let outer_js = var_map
                            .get(outer_mir_v)
                            .cloned()
                            .unwrap_or_else(|| unreserve_fn_or_var_name(outer_mir_v));
                        inner_cap_map.insert(cap_f.clone(), outer_js);
                    }
                }
                let mut arrow_params = Vec::new();
                for (mp_name, mp_ty) in clo_fn.params.iter().skip(1) {
                    let p_stem = strip_mir_local_stem(mp_name, true);
                    let p_js = alloc_unique_js_ident(&p_stem, used_names);
                    inner_var_map.insert(mp_name.clone(), p_js.clone());
                    arrow_params.push(format!(
                        "{p_js}: {}",
                        emit_mir_type_as_js(mp_ty, env.rec_name_map)
                    ));
                }
                let cleaned_clo_body = if clo_fn.ret_ty == MirType::Unit {
                    strip_trailing_unit_return(&clo_fn.body)
                } else {
                    clo_fn.body.clone()
                };
                let mut assigned_in_clo = BTreeSet::new();
                collect_assigned_vars_in_mir_stmt(&cleaned_clo_body, &mut assigned_in_clo);
                let clo_env = JsDecompEnv {
                    assigned_in_cur_fn: &assigned_in_clo,
                    ..*env
                };
                let mut body_buf = String::new();
                emit_mir_stmt_as_js(
                    &cleaned_clo_body,
                    &clo_env,
                    &mut inner_var_map,
                    &inner_cap_map,
                    used_names,
                    &clo_fn.ret_ty,
                    &mut body_buf,
                    4,
                );
                let inline_lines: Vec<String> = body_buf
                    .lines()
                    .map(|l| l.trim().to_string())
                    .filter(|l| !l.is_empty())
                    .collect();
                return format!(
                    "(({}): {} => {{ {} }})",
                    arrow_params.join(", "),
                    emit_mir_type_as_js(ret_type, env.rec_name_map),
                    inline_lines.join(" ")
                );
            }

            let env_js_ty = env
                .rec_name_map
                .get(env_record)
                .cloned()
                .unwrap_or_else(|| unreserve_rec_name(env_record));
            let mut cap_kv = Vec::with_capacity(captures.len());
            for (k, v) in captures {
                let jk = resolve_js_field_name(env.field_name_map, env_record, k);
                let f_rec = match env.rec_field_types.get(&(env_record.clone(), k.clone())) {
                    Some(MirType::Record(r)) => Some(r.as_str()),
                    _ => None,
                };
                let vs =
                    emit_mir_expr_as_js_hinted(v, env, var_map, env_cap_map, used_names, f_rec);
                cap_kv.push(format!("{jk}: {vs}"));
            }
            let env_expr = if cap_kv.is_empty() {
                "{}".to_string()
            } else {
                format!("{{ {} }}", cap_kv.join(", "))
            };
            let cap_env_js = alloc_unique_js_ident("cap_env", used_names);
            let mut lam_params = Vec::with_capacity(param_types.len());
            let mut call_args = vec![cap_env_js.clone()];
            for (i, t) in param_types.iter().enumerate() {
                let ca_js = alloc_unique_js_ident(&format!("ca_{i}"), used_names);
                lam_params.push(format!(
                    "{ca_js}: {}",
                    emit_mir_type_as_js(t, env.rec_name_map)
                ));
                call_args.push(ca_js);
            }
            let fn_js = env
                .fn_name_map
                .get(func_name)
                .cloned()
                .unwrap_or_else(|| unreserve_fn_or_var_name(func_name));
            let ret_js = emit_mir_type_as_js(ret_type, env.rec_name_map);
            let call_stmt = if *ret_type == MirType::Unit {
                format!("{fn_js}({});", call_args.join(", "))
            } else {
                format!("return {fn_js}({});", call_args.join(", "))
            };
            format!(
                "((({cap_env_js}: {env_js_ty}): ({}) => {ret_js} => {{ return (({}): {ret_js} => {{ {call_stmt} }}); }}))({env_expr})",
                param_types
                    .iter()
                    .enumerate()
                    .map(|(i, t)| format!("a{i}: {}", emit_mir_type_as_js(t, env.rec_name_map)))
                    .collect::<Vec<_>>()
                    .join(", "),
                lam_params.join(", ")
            )
        }
        MirExpr::CallClosure { closure, args, .. } => {
            let clo_param_tys: Option<&[MirType]> = match closure.as_ref() {
                MirExpr::MakeClosure { param_types, .. } => Some(param_types.as_slice()),
                MirExpr::RecordGet {
                    field_ty: MirType::Closure { params, .. },
                    ..
                } => Some(params.as_slice()),
                _ => None,
            };
            if let MirExpr::RecordGet {
                field, field_ty, ..
            } = closure.as_ref()
            {
                if field == "push" {
                    // Parameterized zero-capture identity arrow avoids BOTH statement-level `rec.push(...)`
                    // `ArrayPush` parsing AND capturing reassigned outer locals in `paste-back` Pass 2!
                    let fn_v = alloc_unique_js_ident("callee_fn", used_names);
                    let clo_js =
                        emit_mir_expr_as_js(closure, env, var_map, env_cap_map, used_names);
                    let mut a = Vec::with_capacity(args.len());
                    for (idx, x) in args.iter().enumerate() {
                        let arg_rec = match clo_param_tys.and_then(|ps| ps.get(idx)) {
                            Some(MirType::Record(r)) => Some(r.as_str()),
                            _ => None,
                        };
                        a.push(emit_mir_expr_as_js_hinted(
                            x,
                            env,
                            var_map,
                            env_cap_map,
                            used_names,
                            arg_rec,
                        ));
                    }
                    let fty_js = emit_mir_type_as_js(field_ty, env.rec_name_map);
                    return format!(
                        "(((({fn_v}: {fty_js}): {fty_js} => {{ return {fn_v}; }}))({clo_js}))({})",
                        a.join(", ")
                    );
                }
            }
            let clo_js = emit_mir_expr_as_js(closure, env, var_map, env_cap_map, used_names);
            let mut a = Vec::with_capacity(args.len());
            for (idx, x) in args.iter().enumerate() {
                let arg_rec = match clo_param_tys.and_then(|ps| ps.get(idx)) {
                    Some(MirType::Record(r)) => Some(r.as_str()),
                    _ => None,
                };
                a.push(emit_mir_expr_as_js_hinted(
                    x,
                    env,
                    var_map,
                    env_cap_map,
                    used_names,
                    arg_rec,
                ));
            }
            format!("({clo_js})({})", a.join(", "))
        }
        MirExpr::AllocArray { elem_ty, elems } => {
            if elems.is_empty() {
                let ety_s = emit_mir_type_as_js(elem_ty, env.rec_name_map);
                let arr_v = alloc_unique_js_ident("empty_arr", used_names);
                format!(
                    "(((): Array<{ety_s}> => {{ let {arr_v}: Array<{ety_s}> = []; return {arr_v}; }}))()"
                )
            } else {
                let mut vals = Vec::with_capacity(elems.len());
                for x in elems {
                    vals.push(emit_mir_expr_as_js(
                        x,
                        env,
                        var_map,
                        env_cap_map,
                        used_names,
                    ));
                }
                format!("[{}]", vals.join(", "))
            }
        }
        MirExpr::ArrayGet { array, index, .. } => {
            let arr_s = emit_mir_expr_as_js(array, env, var_map, env_cap_map, used_names);
            let idx_s = emit_mir_expr_as_js(index, env, var_map, env_cap_map, used_names);
            format!("({arr_s})[{idx_s}]")
        }
        MirExpr::ArrayLen { array } => {
            format!(
                "({}).length",
                emit_mir_expr_as_js(array, env, var_map, env_cap_map, used_names)
            )
        }
        MirExpr::StrLen { str_expr } => {
            format!(
                "({}).length",
                emit_mir_expr_as_js(str_expr, env, var_map, env_cap_map, used_names)
            )
        }
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => {
            let needs_nominal_wrap = expected_rec != Some(record_name.as_str());
            let rec_v_opt = if needs_nominal_wrap {
                Some(alloc_unique_js_ident("rec_v", used_names))
            } else {
                None
            };
            let lit_js = if fields.is_empty() {
                "{}".to_string()
            } else {
                let mut kv = Vec::with_capacity(fields.len());
                for (k, v) in fields {
                    let jk = resolve_js_field_name(env.field_name_map, record_name, k);
                    let f_rec = match env.rec_field_types.get(&(record_name.clone(), k.clone())) {
                        Some(MirType::Record(r)) => Some(r.as_str()),
                        _ => None,
                    };
                    let vs =
                        emit_mir_expr_as_js_hinted(v, env, var_map, env_cap_map, used_names, f_rec);
                    kv.push(format!("{jk}: {vs}"));
                }
                format!("{{ {} }}", kv.join(", "))
            };
            if let Some(rec_v) = rec_v_opt {
                let rty_s = env
                    .rec_name_map
                    .get(record_name)
                    .cloned()
                    .unwrap_or_else(|| unreserve_rec_name(record_name));
                format!("((({rec_v}: {rty_s}): {rty_s} => {{ return {rec_v}; }}))({lit_js})")
            } else {
                lit_js
            }
        }
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            ..
        } => {
            if matches!(record.as_ref(), MirExpr::Var(v) if v == "__env") {
                if let Some(outer_js) = env_cap_map.get(field) {
                    return outer_js.clone();
                }
            }
            let jfield = resolve_js_field_name(env.field_name_map, record_name, field);
            format!(
                "({}).{jfield}",
                emit_mir_expr_as_js(record, env, var_map, env_cap_map, used_names)
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_mir_stmt_as_js(
    stmt: &MirStmt,
    env: &JsDecompEnv<'_>,
    var_map: &mut HashMap<String, String>,
    env_cap_map: &HashMap<String, String>,
    used_names: &mut BTreeSet<String>,
    fn_ret_ty: &MirType,
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    match stmt {
        MirStmt::Skip => {}
        MirStmt::Let { name, ty, init } => {
            // Elide compiler-generated `let c_<fv>_<id> = __env.cap_<fv>` unpack bindings
            // ONLY when `name` is never reassigned inside this closure (`!assigned_in_cur_fn.contains(name)`)!
            if !env.assigned_in_cur_fn.contains(name) {
                if let MirExpr::RecordGet { record, field, .. } = init {
                    if matches!(record.as_ref(), MirExpr::Var(v) if v == "__env") {
                        if let Some(outer_js) = env_cap_map.get(field).cloned() {
                            var_map.insert(name.clone(), outer_js);
                            return;
                        }
                    }
                }
            }
            let init_rec = match ty {
                MirType::Record(r) => Some(r.as_str()),
                _ => None,
            };
            let init_js = match init {
                MirExpr::AllocArray { elems, .. } if elems.is_empty() => "[]".to_string(),
                _ => emit_mir_expr_as_js_hinted(
                    init,
                    env,
                    var_map,
                    env_cap_map,
                    used_names,
                    init_rec,
                ),
            };
            let stem = strip_mir_local_stem(name, false);
            let js_var = alloc_unique_js_ident(&stem, used_names);
            var_map.insert(name.clone(), js_var.clone());
            let _ = writeln!(
                out,
                "{pad}let {js_var}: {} = {init_js};",
                emit_mir_type_as_js(ty, env.rec_name_map)
            );
        }
        MirStmt::Assign { name, value } => {
            let rhs_js = emit_mir_expr_as_js(value, env, var_map, env_cap_map, used_names);
            let lhs_js = var_map
                .get(name)
                .cloned()
                .unwrap_or_else(|| unreserve_fn_or_var_name(name));
            let _ = writeln!(out, "{pad}{lhs_js} = {rhs_js};");
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            let arr_s = emit_mir_expr_as_js(array, env, var_map, env_cap_map, used_names);
            let idx_s = emit_mir_expr_as_js(index, env, var_map, env_cap_map, used_names);
            let val_s = emit_mir_expr_as_js(value, env, var_map, env_cap_map, used_names);
            let _ = writeln!(out, "{pad}({arr_s})[{idx_s}] = {val_s};");
        }
        MirStmt::ArrayPush { array, value } => {
            let arr_s = emit_mir_expr_as_js(array, env, var_map, env_cap_map, used_names);
            let val_s = emit_mir_expr_as_js(value, env, var_map, env_cap_map, used_names);
            let _ = writeln!(out, "{pad}({arr_s}).push({val_s});");
        }
        MirStmt::RecordSet {
            record,
            record_name,
            field,
            value,
        } => {
            let jfield = resolve_js_field_name(env.field_name_map, record_name, field);
            let f_rec = match env
                .rec_field_types
                .get(&(record_name.clone(), field.clone()))
            {
                Some(MirType::Record(r)) => Some(r.as_str()),
                _ => None,
            };
            let rec_s = emit_mir_expr_as_js(record, env, var_map, env_cap_map, used_names);
            let val_s =
                emit_mir_expr_as_js_hinted(value, env, var_map, env_cap_map, used_names, f_rec);
            let _ = writeln!(out, "{pad}({rec_s}).{jfield} = {val_s};");
        }
        MirStmt::Print { expr, .. } => {
            let _ = writeln!(
                out,
                "{pad}console.log({});",
                emit_mir_expr_as_js(expr, env, var_map, env_cap_map, used_names)
            );
        }
        MirStmt::ExprStmt(e) => {
            let _ = writeln!(
                out,
                "{pad}{};",
                emit_mir_expr_as_js(e, env, var_map, env_cap_map, used_names)
            );
        }
        MirStmt::Seq(a, b) => {
            emit_mir_stmt_as_js(
                a,
                env,
                var_map,
                env_cap_map,
                used_names,
                fn_ret_ty,
                out,
                indent,
            );
            emit_mir_stmt_as_js(
                b,
                env,
                var_map,
                env_cap_map,
                used_names,
                fn_ret_ty,
                out,
                indent,
            );
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let cs = emit_mir_expr_as_js(cond, env, var_map, env_cap_map, used_names);
            let _ = writeln!(out, "{pad}if ({cs}) {{");
            let mut then_map = var_map.clone();
            emit_mir_stmt_as_js(
                then_s,
                env,
                &mut then_map,
                env_cap_map,
                used_names,
                fn_ret_ty,
                out,
                indent + 4,
            );
            if **else_s == MirStmt::Skip {
                let _ = writeln!(out, "{pad}}}");
            } else {
                let _ = writeln!(out, "{pad}}} else {{");
                let mut else_map = var_map.clone();
                emit_mir_stmt_as_js(
                    else_s,
                    env,
                    &mut else_map,
                    env_cap_map,
                    used_names,
                    fn_ret_ty,
                    out,
                    indent + 4,
                );
                let _ = writeln!(out, "{pad}}}");
            }
        }
        MirStmt::While { cond, step, body } => match step.as_deref() {
            None | Some(MirStmt::Skip) => {
                let cs = emit_mir_expr_as_js(cond, env, var_map, env_cap_map, used_names);
                let _ = writeln!(out, "{pad}while ({cs}) {{");
                let mut body_map = var_map.clone();
                emit_mir_stmt_as_js(
                    body,
                    env,
                    &mut body_map,
                    env_cap_map,
                    used_names,
                    fn_ret_ty,
                    out,
                    indent + 4,
                );
                let _ = writeln!(out, "{pad}}}");
            }
            Some(st) => {
                let cs = emit_mir_expr_as_js(cond, env, var_map, env_cap_map, used_names);
                let mut step_js = String::new();
                let mut step_map = var_map.clone();
                emit_mir_stmt_as_js(
                    st,
                    env,
                    &mut step_map,
                    env_cap_map,
                    used_names,
                    fn_ret_ty,
                    &mut step_js,
                    0,
                );
                let step_clean = if !is_simple_for_step_stmt(st) {
                    let inline_stmts: Vec<String> = step_js
                        .lines()
                        .map(|l| l.trim().to_string())
                        .filter(|l| !l.is_empty())
                        .collect();
                    format!("(((): void => {{ {} }}))()", inline_stmts.join(" "))
                } else {
                    step_js.trim().trim_end_matches(';').to_string()
                };
                let _ = writeln!(out, "{pad}for (; {cs}; {step_clean}) {{");
                let mut body_map = var_map.clone();
                emit_mir_stmt_as_js(
                    body,
                    env,
                    &mut body_map,
                    env_cap_map,
                    used_names,
                    fn_ret_ty,
                    out,
                    indent + 4,
                );
                let _ = writeln!(out, "{pad}}}");
            }
        },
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
            let ret_rec = match fn_ret_ty {
                MirType::Record(r) => Some(r.as_str()),
                _ => None,
            };
            let _ = writeln!(
                out,
                "{pad}return {};",
                emit_mir_expr_as_js_hinted(e, env, var_map, env_cap_map, used_names, ret_rec)
            );
        }
    }
}

fn is_simple_for_step_stmt(st: &MirStmt) -> bool {
    matches!(
        st,
        MirStmt::Assign { .. }
            | MirStmt::ArraySet { .. }
            | MirStmt::ArrayPush { .. }
            | MirStmt::RecordSet { .. }
            | MirStmt::Print { .. }
            | MirStmt::ExprStmt(_)
    )
}

fn validate_mir_value_type(ty: &MirType) -> Result<(), String> {
    match ty {
        MirType::Num | MirType::Bool | MirType::Str | MirType::Record(_) => Ok(()),
        MirType::Unit => Err(
            "Invalid 'void' (`MirType::Unit`) in value, parameter, field, or array position"
                .to_string(),
        ),
        MirType::Array(inner) => validate_mir_value_type(inner),
        MirType::Closure { params, ret } => {
            for p in params {
                validate_mir_value_type(p)?;
            }
            if **ret != MirType::Unit {
                validate_mir_value_type(ret)?;
            }
            Ok(())
        }
    }
}

fn collect_assigned_vars_in_mir_stmt(s: &MirStmt, out: &mut BTreeSet<String>) {
    match s {
        MirStmt::Assign { name, .. } => {
            out.insert(name.clone());
        }
        MirStmt::Seq(a, b) => {
            collect_assigned_vars_in_mir_stmt(a, out);
            collect_assigned_vars_in_mir_stmt(b, out);
        }
        MirStmt::If { then_s, else_s, .. } => {
            collect_assigned_vars_in_mir_stmt(then_s, out);
            collect_assigned_vars_in_mir_stmt(else_s, out);
        }
        MirStmt::While { step, body, .. } => {
            if let Some(st) = step.as_deref() {
                collect_assigned_vars_in_mir_stmt(st, out);
            }
            collect_assigned_vars_in_mir_stmt(body, out);
        }
        _ => {}
    }
}

fn collect_all_ident_names_in_mir_expr(e: &MirExpr, out: &mut BTreeSet<String>) {
    match e {
        MirExpr::Var(v) => {
            out.insert(v.clone());
        }
        MirExpr::Unary { expr, .. } => collect_all_ident_names_in_mir_expr(expr, out),
        MirExpr::Binary { lhs, rhs, .. } => {
            collect_all_ident_names_in_mir_expr(lhs, out);
            collect_all_ident_names_in_mir_expr(rhs, out);
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_all_ident_names_in_mir_expr(cond, out);
            collect_all_ident_names_in_mir_expr(then_e, out);
            collect_all_ident_names_in_mir_expr(else_e, out);
        }
        MirExpr::Call { args, .. } | MirExpr::AllocArray { elems: args, .. } => {
            for a in args {
                collect_all_ident_names_in_mir_expr(a, out);
            }
        }
        MirExpr::MakeClosure { captures, .. } => {
            for (_, ce) in captures {
                collect_all_ident_names_in_mir_expr(ce, out);
            }
        }
        MirExpr::CallClosure { closure, args, .. } => {
            collect_all_ident_names_in_mir_expr(closure, out);
            for a in args {
                collect_all_ident_names_in_mir_expr(a, out);
            }
        }
        MirExpr::ArrayGet { array, index, .. } => {
            collect_all_ident_names_in_mir_expr(array, out);
            collect_all_ident_names_in_mir_expr(index, out);
        }
        MirExpr::ArrayLen { array } => collect_all_ident_names_in_mir_expr(array, out),
        MirExpr::StrLen { str_expr } => collect_all_ident_names_in_mir_expr(str_expr, out),
        MirExpr::AllocRecord { fields, .. } => {
            for (_, fe) in fields {
                collect_all_ident_names_in_mir_expr(fe, out);
            }
        }
        MirExpr::RecordGet { record, .. } => collect_all_ident_names_in_mir_expr(record, out),
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {}
    }
}

fn collect_free_vars_in_mir_stmt(
    s: &MirStmt,
    local_bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match s {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => {}
        MirStmt::Let { name, init, .. } => {
            let mut tmp = BTreeSet::new();
            collect_all_ident_names_in_mir_expr(init, &mut tmp);
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
            local_bound.insert(name.clone());
        }
        MirStmt::Assign { name, value } => {
            if !local_bound.contains(name) {
                out.insert(name.clone());
            }
            let mut tmp = BTreeSet::new();
            collect_all_ident_names_in_mir_expr(value, &mut tmp);
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            let mut tmp = BTreeSet::new();
            for e in [array, index, value] {
                collect_all_ident_names_in_mir_expr(e, &mut tmp);
            }
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
        }
        MirStmt::ArrayPush { array, value }
        | MirStmt::RecordSet {
            record: array,
            value,
            ..
        } => {
            let mut tmp = BTreeSet::new();
            for e in [array, value] {
                collect_all_ident_names_in_mir_expr(e, &mut tmp);
            }
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
        }
        MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
            let mut tmp = BTreeSet::new();
            collect_all_ident_names_in_mir_expr(expr, &mut tmp);
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
        }
        MirStmt::Seq(a, b) => {
            collect_free_vars_in_mir_stmt(a, local_bound, out);
            collect_free_vars_in_mir_stmt(b, local_bound, out);
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let mut tmp = BTreeSet::new();
            collect_all_ident_names_in_mir_expr(cond, &mut tmp);
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
            let mut b1 = local_bound.clone();
            collect_free_vars_in_mir_stmt(then_s, &mut b1, out);
            let mut b2 = local_bound.clone();
            collect_free_vars_in_mir_stmt(else_s, &mut b2, out);
        }
        MirStmt::While { cond, step, body } => {
            let mut tmp = BTreeSet::new();
            collect_all_ident_names_in_mir_expr(cond, &mut tmp);
            for v in tmp {
                if !local_bound.contains(&v) {
                    out.insert(v);
                }
            }
            if let Some(st) = step.as_deref() {
                let mut bs = local_bound.clone();
                collect_free_vars_in_mir_stmt(st, &mut bs, out);
            }
            let mut bb = local_bound.clone();
            collect_free_vars_in_mir_stmt(body, &mut bb, out);
        }
    }
}

fn find_step_iife_captured_mutated_vars(
    s: &MirStmt,
    in_scope: &mut HashMap<String, MirType>,
    assigned: &BTreeSet<String>,
    to_box: &mut std::collections::BTreeMap<String, MirType>,
    all_names: &mut BTreeSet<String>,
) {
    match s {
        MirStmt::Let { name, ty, init } => {
            all_names.insert(name.clone());
            collect_all_ident_names_in_mir_expr(init, all_names);
            in_scope.insert(name.clone(), ty.clone());
        }
        MirStmt::Assign { name, value } => {
            all_names.insert(name.clone());
            collect_all_ident_names_in_mir_expr(value, all_names);
        }
        MirStmt::Seq(a, b) => {
            find_step_iife_captured_mutated_vars(a, in_scope, assigned, to_box, all_names);
            find_step_iife_captured_mutated_vars(b, in_scope, assigned, to_box, all_names);
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            collect_all_ident_names_in_mir_expr(cond, all_names);
            let mut s1 = in_scope.clone();
            find_step_iife_captured_mutated_vars(then_s, &mut s1, assigned, to_box, all_names);
            let mut s2 = in_scope.clone();
            find_step_iife_captured_mutated_vars(else_s, &mut s2, assigned, to_box, all_names);
        }
        MirStmt::While { cond, step, body } => {
            collect_all_ident_names_in_mir_expr(cond, all_names);
            if let Some(st) = step.as_deref() {
                if !is_simple_for_step_stmt(st) {
                    let mut local_bound = BTreeSet::new();
                    let mut step_free = BTreeSet::new();
                    collect_free_vars_in_mir_stmt(st, &mut local_bound, &mut step_free);
                    for fv in step_free {
                        if assigned.contains(&fv) {
                            if let Some(vty) = in_scope.get(&fv) {
                                to_box.entry(fv).or_insert_with(|| vty.clone());
                            }
                        }
                    }
                }
                let mut ss = in_scope.clone();
                find_step_iife_captured_mutated_vars(st, &mut ss, assigned, to_box, all_names);
            }
            let mut sb = in_scope.clone();
            find_step_iife_captured_mutated_vars(body, &mut sb, assigned, to_box, all_names);
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            for e in [array, index, value] {
                collect_all_ident_names_in_mir_expr(e, all_names);
            }
        }
        MirStmt::ArrayPush { array, value }
        | MirStmt::RecordSet {
            record: array,
            value,
            ..
        } => {
            for e in [array, value] {
                collect_all_ident_names_in_mir_expr(e, all_names);
            }
        }
        MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
            collect_all_ident_names_in_mir_expr(expr, all_names);
        }
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => {}
    }
}

fn rewrite_boxed_var_in_mir_expr(
    e: &MirExpr,
    target_var: &str,
    cell_var: &str,
    cell_rec: &str,
    val_ty: &MirType,
) -> MirExpr {
    match e {
        MirExpr::Var(v) if v == target_var => MirExpr::RecordGet {
            record: Box::new(MirExpr::Var(cell_var.to_string())),
            record_name: cell_rec.to_string(),
            field: "value".to_string(),
            field_ty: val_ty.clone(),
        },
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => e.clone(),
        MirExpr::Unary { op, expr } => MirExpr::Unary {
            op: *op,
            expr: Box::new(rewrite_boxed_var_in_mir_expr(
                expr, target_var, cell_var, cell_rec, val_ty,
            )),
        },
        MirExpr::Binary { op, lhs, rhs } => MirExpr::Binary {
            op: *op,
            lhs: Box::new(rewrite_boxed_var_in_mir_expr(
                lhs, target_var, cell_var, cell_rec, val_ty,
            )),
            rhs: Box::new(rewrite_boxed_var_in_mir_expr(
                rhs, target_var, cell_var, cell_rec, val_ty,
            )),
        },
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => MirExpr::Ternary {
            cond: Box::new(rewrite_boxed_var_in_mir_expr(
                cond, target_var, cell_var, cell_rec, val_ty,
            )),
            then_e: Box::new(rewrite_boxed_var_in_mir_expr(
                then_e, target_var, cell_var, cell_rec, val_ty,
            )),
            else_e: Box::new(rewrite_boxed_var_in_mir_expr(
                else_e, target_var, cell_var, cell_rec, val_ty,
            )),
        },
        MirExpr::Call { callee, args } => MirExpr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| rewrite_boxed_var_in_mir_expr(a, target_var, cell_var, cell_rec, val_ty))
                .collect(),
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
                .map(|(k, ce)| {
                    (
                        k.clone(),
                        rewrite_boxed_var_in_mir_expr(ce, target_var, cell_var, cell_rec, val_ty),
                    )
                })
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(rewrite_boxed_var_in_mir_expr(
                closure, target_var, cell_var, cell_rec, val_ty,
            )),
            args: args
                .iter()
                .map(|a| rewrite_boxed_var_in_mir_expr(a, target_var, cell_var, cell_rec, val_ty))
                .collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems
                .iter()
                .map(|x| rewrite_boxed_var_in_mir_expr(x, target_var, cell_var, cell_rec, val_ty))
                .collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(rewrite_boxed_var_in_mir_expr(
                array, target_var, cell_var, cell_rec, val_ty,
            )),
            index: Box::new(rewrite_boxed_var_in_mir_expr(
                index, target_var, cell_var, cell_rec, val_ty,
            )),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(rewrite_boxed_var_in_mir_expr(
                array, target_var, cell_var, cell_rec, val_ty,
            )),
        },
        MirExpr::StrLen { str_expr } => MirExpr::StrLen {
            str_expr: Box::new(rewrite_boxed_var_in_mir_expr(
                str_expr, target_var, cell_var, cell_rec, val_ty,
            )),
        },
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, fe)| {
                    (
                        k.clone(),
                        rewrite_boxed_var_in_mir_expr(fe, target_var, cell_var, cell_rec, val_ty),
                    )
                })
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(rewrite_boxed_var_in_mir_expr(
                record, target_var, cell_var, cell_rec, val_ty,
            )),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
    }
}

fn rewrite_boxed_var_in_mir_stmt(
    s: &MirStmt,
    target_var: &str,
    cell_var: &str,
    cell_rec: &str,
    val_ty: &MirType,
) -> MirStmt {
    match s {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => s.clone(),
        MirStmt::Let { name, ty, init } => {
            let new_init =
                rewrite_boxed_var_in_mir_expr(init, target_var, cell_var, cell_rec, val_ty);
            if name == target_var {
                MirStmt::Let {
                    name: cell_var.to_string(),
                    ty: MirType::Record(cell_rec.to_string()),
                    init: MirExpr::AllocRecord {
                        record_name: cell_rec.to_string(),
                        fields: vec![("value".to_string(), new_init)],
                    },
                }
            } else {
                MirStmt::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    init: new_init,
                }
            }
        }
        MirStmt::Assign { name, value } => {
            let new_val =
                rewrite_boxed_var_in_mir_expr(value, target_var, cell_var, cell_rec, val_ty);
            if name == target_var {
                MirStmt::RecordSet {
                    record: MirExpr::Var(cell_var.to_string()),
                    record_name: cell_rec.to_string(),
                    field: "value".to_string(),
                    value: new_val,
                }
            } else {
                MirStmt::Assign {
                    name: name.clone(),
                    value: new_val,
                }
            }
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => MirStmt::ArraySet {
            array: rewrite_boxed_var_in_mir_expr(array, target_var, cell_var, cell_rec, val_ty),
            index: rewrite_boxed_var_in_mir_expr(index, target_var, cell_var, cell_rec, val_ty),
            value: rewrite_boxed_var_in_mir_expr(value, target_var, cell_var, cell_rec, val_ty),
        },
        MirStmt::ArrayPush { array, value } => MirStmt::ArrayPush {
            array: rewrite_boxed_var_in_mir_expr(array, target_var, cell_var, cell_rec, val_ty),
            value: rewrite_boxed_var_in_mir_expr(value, target_var, cell_var, cell_rec, val_ty),
        },
        MirStmt::RecordSet {
            record,
            record_name,
            field,
            value,
        } => MirStmt::RecordSet {
            record: rewrite_boxed_var_in_mir_expr(record, target_var, cell_var, cell_rec, val_ty),
            record_name: record_name.clone(),
            field: field.clone(),
            value: rewrite_boxed_var_in_mir_expr(value, target_var, cell_var, cell_rec, val_ty),
        },
        MirStmt::Print { expr, ty } => MirStmt::Print {
            expr: rewrite_boxed_var_in_mir_expr(expr, target_var, cell_var, cell_rec, val_ty),
            ty: ty.clone(),
        },
        MirStmt::ExprStmt(e) => MirStmt::ExprStmt(rewrite_boxed_var_in_mir_expr(
            e, target_var, cell_var, cell_rec, val_ty,
        )),
        MirStmt::Return(e) => MirStmt::Return(rewrite_boxed_var_in_mir_expr(
            e, target_var, cell_var, cell_rec, val_ty,
        )),
        MirStmt::Seq(a, b) => MirStmt::Seq(
            Box::new(rewrite_boxed_var_in_mir_stmt(
                a, target_var, cell_var, cell_rec, val_ty,
            )),
            Box::new(rewrite_boxed_var_in_mir_stmt(
                b, target_var, cell_var, cell_rec, val_ty,
            )),
        ),
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => MirStmt::If {
            cond: rewrite_boxed_var_in_mir_expr(cond, target_var, cell_var, cell_rec, val_ty),
            then_s: Box::new(rewrite_boxed_var_in_mir_stmt(
                then_s, target_var, cell_var, cell_rec, val_ty,
            )),
            else_s: Box::new(rewrite_boxed_var_in_mir_stmt(
                else_s, target_var, cell_var, cell_rec, val_ty,
            )),
        },
        MirStmt::While { cond, step, body } => MirStmt::While {
            cond: rewrite_boxed_var_in_mir_expr(cond, target_var, cell_var, cell_rec, val_ty),
            step: step.as_ref().map(|st| {
                Box::new(rewrite_boxed_var_in_mir_stmt(
                    st, target_var, cell_var, cell_rec, val_ty,
                ))
            }),
            body: Box::new(rewrite_boxed_var_in_mir_stmt(
                body, target_var, cell_var, cell_rec, val_ty,
            )),
        },
    }
}

fn ensure_mir_cell_record_for_type(recs: &mut Vec<RecordDef>, val_ty: &MirType) -> String {
    if let Some(existing) = recs.iter().find(|r| {
        r.name.starts_with("Cell_")
            && r.fields.len() == 1
            && r.fields[0] == ("value".to_string(), val_ty.clone())
    }) {
        return existing.name.clone();
    }
    let stem = match val_ty {
        MirType::Num => "Cell_Num".to_string(),
        MirType::Bool => "Cell_Bool".to_string(),
        MirType::Str => "Cell_Str".to_string(),
        MirType::Record(r) => format!("Cell_{r}"),
        _ => format!("Cell_Box_{}", recs.len()),
    };
    let mut rname = stem.clone();
    let mut k = 1usize;
    while recs.iter().any(|r| r.name == rname) {
        rname = format!("{stem}_{k}");
        k += 1;
    }
    recs.push(RecordDef {
        name: rname.clone(),
        fields: vec![("value".to_string(), val_ty.clone())],
    });
    rname
}

/// Pre-box any unboxed `MirStmt::Assign`-mutated local/param in `f` that is referenced inside a
/// non-simple `MirStmt::While.step` (`(((): void => { ... }))()` IIFE) so Pass-1 Canonical JS
/// already matches Pass-2's `Cell_*` boxing (`canon_js_2 == canon_js`)!
fn box_step_iife_captured_mutated_locals(raw_mir: &MirProgram) -> MirProgram {
    let mut out_mir = raw_mir.clone();
    for f in &mut out_mir.functions {
        let mut assigned = BTreeSet::new();
        collect_assigned_vars_in_mir_stmt(&f.body, &mut assigned);
        if assigned.is_empty() {
            continue;
        }
        let mut in_scope = HashMap::new();
        let mut param_set = BTreeSet::new();
        let mut all_names = BTreeSet::new();
        for (pn, pt) in &f.params {
            all_names.insert(pn.clone());
            if pn != "__env" {
                in_scope.insert(pn.clone(), pt.clone());
                param_set.insert(pn.clone());
            }
        }
        let mut to_box = std::collections::BTreeMap::new();
        find_step_iife_captured_mutated_vars(
            &f.body,
            &mut in_scope,
            &assigned,
            &mut to_box,
            &mut all_names,
        );
        for (v, vty) in to_box {
            let cell_rec = ensure_mir_cell_record_for_type(&mut out_mir.records, &vty);
            let is_param = param_set.contains(&v);
            let clean_stem = strip_mir_local_stem(&v, is_param);
            let mut idx = 0usize;
            let cell_var = loop {
                let cand = format!("cell_{clean_stem}_{idx}");
                if !all_names.contains(&cand) {
                    all_names.insert(cand.clone());
                    break cand;
                }
                idx += 1;
            };
            let rewritten = rewrite_boxed_var_in_mir_stmt(&f.body, &v, &cell_var, &cell_rec, &vty);
            if is_param {
                f.body = MirStmt::Seq(
                    Box::new(MirStmt::Let {
                        name: cell_var,
                        ty: MirType::Record(cell_rec.clone()),
                        init: MirExpr::AllocRecord {
                            record_name: cell_rec,
                            fields: vec![("value".to_string(), MirExpr::Var(v))],
                        },
                    }),
                    Box::new(rewritten),
                );
            } else {
                f.body = rewritten;
            }
        }
    }
    out_mir
}

fn strip_trailing_unit_return(s: &MirStmt) -> MirStmt {
    match s {
        MirStmt::Return(MirExpr::UnitLit) => MirStmt::Skip,
        MirStmt::Seq(a, b) => match b.as_ref() {
            MirStmt::Return(MirExpr::UnitLit) => (**a).clone(),
            _ => MirStmt::Seq(a.clone(), Box::new(strip_trailing_unit_return(b))),
        },
        other => other.clone(),
    }
}

/// Synthesize canonical, statically typechecked Typed JavaScript directly from `MirProgram`
/// (enabling footer-less `C++20 -> Typed JS` and `C# 13 -> Typed JS` `paste-back` authoring!).
pub fn decompile_mir_to_canonical_js(mir: &MirProgram) -> Result<String, String> {
    Ok(decompile_mir_to_canonical_js_with_maps(mir)?.0)
}

#[allow(clippy::type_complexity)]
fn decompile_mir_to_canonical_js_with_maps(
    raw_mir: &MirProgram,
) -> Result<(String, HashMap<String, String>, HashMap<String, String>), String> {
    for r in &raw_mir.records {
        let mut seen = BTreeSet::new();
        for (fk, ft) in &r.fields {
            if !seen.insert(fk.as_str()) {
                return Err(format!("Duplicate field '{fk}' in MIR record '{}'", r.name));
            }
            validate_mir_value_type(ft)?;
        }
    }
    fn validate_mir_expr_value_types(e: &MirExpr) -> Result<(), String> {
        match e {
            MirExpr::NumLit(_)
            | MirExpr::BoolLit(_)
            | MirExpr::StrLit(_)
            | MirExpr::UnitLit
            | MirExpr::Var(_) => Ok(()),
            MirExpr::Unary { expr: inner, .. }
            | MirExpr::ArrayLen { array: inner }
            | MirExpr::StrLen { str_expr: inner } => validate_mir_expr_value_types(inner),
            MirExpr::Binary { lhs, rhs, .. } => {
                validate_mir_expr_value_types(lhs)?;
                validate_mir_expr_value_types(rhs)
            }
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                validate_mir_expr_value_types(cond)?;
                validate_mir_expr_value_types(then_e)?;
                validate_mir_expr_value_types(else_e)
            }
            MirExpr::Call { args, .. } => {
                for a in args {
                    validate_mir_expr_value_types(a)?;
                }
                Ok(())
            }
            MirExpr::MakeClosure {
                captures,
                param_types,
                ret_type,
                ..
            } => {
                for pt in param_types {
                    validate_mir_value_type(pt)?;
                }
                if *ret_type != MirType::Unit {
                    validate_mir_value_type(ret_type)?;
                }
                for (_, ce) in captures {
                    validate_mir_expr_value_types(ce)?;
                }
                Ok(())
            }
            MirExpr::CallClosure { closure, args, .. } => {
                validate_mir_expr_value_types(closure)?;
                for a in args {
                    validate_mir_expr_value_types(a)?;
                }
                Ok(())
            }
            MirExpr::AllocArray { elem_ty, elems } => {
                validate_mir_value_type(elem_ty)?;
                for el in elems {
                    validate_mir_expr_value_types(el)?;
                }
                Ok(())
            }
            MirExpr::ArrayGet {
                array,
                index,
                elem_ty,
            } => {
                validate_mir_value_type(elem_ty)?;
                validate_mir_expr_value_types(array)?;
                validate_mir_expr_value_types(index)
            }
            MirExpr::AllocRecord { fields, .. } => {
                for (_, fe) in fields {
                    validate_mir_expr_value_types(fe)?;
                }
                Ok(())
            }
            MirExpr::RecordGet {
                record, field_ty, ..
            } => {
                validate_mir_value_type(field_ty)?;
                validate_mir_expr_value_types(record)
            }
        }
    }
    fn validate_mir_stmt_value_types(s: &MirStmt) -> Result<(), String> {
        match s {
            MirStmt::Skip | MirStmt::Break | MirStmt::Continue => Ok(()),
            MirStmt::Let { ty, init, .. } => {
                validate_mir_value_type(ty)?;
                validate_mir_expr_value_types(init)
            }
            MirStmt::Assign { value, .. } => validate_mir_expr_value_types(value),
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                validate_mir_expr_value_types(array)?;
                validate_mir_expr_value_types(index)?;
                validate_mir_expr_value_types(value)
            }
            MirStmt::ArrayPush { array, value }
            | MirStmt::RecordSet {
                record: array,
                value,
                ..
            } => {
                validate_mir_expr_value_types(array)?;
                validate_mir_expr_value_types(value)
            }
            MirStmt::Print { expr, ty } => {
                validate_mir_value_type(ty)?;
                validate_mir_expr_value_types(expr)
            }
            MirStmt::ExprStmt(e) | MirStmt::Return(e) => validate_mir_expr_value_types(e),
            MirStmt::Seq(a, b) => {
                validate_mir_stmt_value_types(a)?;
                validate_mir_stmt_value_types(b)
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                validate_mir_expr_value_types(cond)?;
                validate_mir_stmt_value_types(then_s)?;
                validate_mir_stmt_value_types(else_s)
            }
            MirStmt::While { cond, step, body } => {
                validate_mir_expr_value_types(cond)?;
                if let Some(st) = step {
                    validate_mir_stmt_value_types(st)?;
                }
                validate_mir_stmt_value_types(body)
            }
        }
    }
    for f in &raw_mir.functions {
        for (_, pt) in &f.params {
            validate_mir_value_type(pt)?;
        }
        if f.ret_ty != MirType::Unit {
            validate_mir_value_type(&f.ret_ty)?;
        }
        validate_mir_stmt_value_types(&f.body)?;
    }

    let boxed_mir = box_step_iife_captured_mutated_locals(raw_mir);
    let mir = &boxed_mir;

    for f in &mir.functions {
        if crate::backend::cpp_emitter::mir_stmt_has_bad_while_step(&f.body) {
            return Err(format!(
                "StepLambdaControlFlowUnsupported in '{}': Return/Break/Continue forbidden inside MirStmt::While.step",
                f.name
            ));
        }
        if f.ret_ty != MirType::Unit && !js_mir_stmt_definitely_returns(&f.body) {
            return Err(format!(
                "MirNonVoidMissingReturn in '{}': non-void MIR function does not return on all control-flow paths",
                f.name
            ));
        }
    }

    let mut rec_field_types: HashMap<(String, String), MirType> = HashMap::new();
    for r in &mir.records {
        for (k, ft) in &r.fields {
            rec_field_types.insert((r.name.clone(), k.clone()), ft.clone());
        }
    }
    let mut fn_sigs: HashMap<String, (Vec<MirType>, MirType)> = HashMap::new();
    for f in &mir.functions {
        fn_sigs.insert(
            f.name.clone(),
            (
                f.params.iter().map(|(_, t)| t.clone()).collect(),
                f.ret_ty.clone(),
            ),
        );
    }

    // Identify closure-lifted helpers (`closure_fn_*` / `fnwrap_*`):
    // - `mc >= 1` with no direct `Call`, all-`Var` captures, and zero `MirStmt::Assign`-mutated
    //   captured locals: unlift into JS arrows at every site;
    // - `mc == 0` with no direct `Call`: dead lifted closure helper, elided cleanly!
    let mut direct_calls = BTreeSet::new();
    let mut make_closure_counts: HashMap<String, usize> = HashMap::new();
    let mut non_var_capture_fns = BTreeSet::new();
    let mut dummy_recs = BTreeSet::new();
    for f in &mir.functions {
        let mut assigned_in_f = BTreeSet::new();
        collect_assigned_vars_in_mir_stmt(&f.body, &mut assigned_in_f);
        collect_stmt_refs(
            &f.body,
            &mut direct_calls,
            &mut make_closure_counts,
            &mut non_var_capture_fns,
            &mut dummy_recs,
            None,
            &assigned_in_f,
        );
    }

    fn mir_expr_uses_env_cleanly(e: &MirExpr, allowed_fields: &BTreeSet<String>) -> bool {
        match e {
            MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {
                true
            }
            MirExpr::Var(v) => v != "__env",
            MirExpr::RecordGet { record, field, .. } => {
                if matches!(record.as_ref(), MirExpr::Var(v) if v == "__env") {
                    allowed_fields.contains(field)
                } else {
                    mir_expr_uses_env_cleanly(record, allowed_fields)
                }
            }
            MirExpr::Unary { expr: inner, .. }
            | MirExpr::ArrayLen { array: inner }
            | MirExpr::StrLen { str_expr: inner } => {
                mir_expr_uses_env_cleanly(inner, allowed_fields)
            }
            MirExpr::Binary { lhs, rhs, .. }
            | MirExpr::ArrayGet {
                array: lhs,
                index: rhs,
                ..
            } => {
                mir_expr_uses_env_cleanly(lhs, allowed_fields)
                    && mir_expr_uses_env_cleanly(rhs, allowed_fields)
            }
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                mir_expr_uses_env_cleanly(cond, allowed_fields)
                    && mir_expr_uses_env_cleanly(then_e, allowed_fields)
                    && mir_expr_uses_env_cleanly(else_e, allowed_fields)
            }
            MirExpr::Call { args, .. } | MirExpr::AllocArray { elems: args, .. } => args
                .iter()
                .all(|a| mir_expr_uses_env_cleanly(a, allowed_fields)),
            MirExpr::CallClosure { closure, args, .. } => {
                mir_expr_uses_env_cleanly(closure, allowed_fields)
                    && args
                        .iter()
                        .all(|a| mir_expr_uses_env_cleanly(a, allowed_fields))
            }
            MirExpr::MakeClosure { captures, .. }
            | MirExpr::AllocRecord {
                fields: captures, ..
            } => captures
                .iter()
                .all(|(_, v)| mir_expr_uses_env_cleanly(v, allowed_fields)),
        }
    }

    fn mir_stmt_uses_env_cleanly(s: &MirStmt, allowed_fields: &BTreeSet<String>) -> bool {
        match s {
            MirStmt::Skip | MirStmt::Break | MirStmt::Continue => true,
            MirStmt::Let { name, init, .. } => {
                name != "__env" && mir_expr_uses_env_cleanly(init, allowed_fields)
            }
            MirStmt::Assign { name, value } => {
                name != "__env" && mir_expr_uses_env_cleanly(value, allowed_fields)
            }
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                mir_expr_uses_env_cleanly(array, allowed_fields)
                    && mir_expr_uses_env_cleanly(index, allowed_fields)
                    && mir_expr_uses_env_cleanly(value, allowed_fields)
            }
            MirStmt::ArrayPush { array, value } => {
                mir_expr_uses_env_cleanly(array, allowed_fields)
                    && mir_expr_uses_env_cleanly(value, allowed_fields)
            }
            MirStmt::RecordSet { record, value, .. } => {
                !matches!(record, MirExpr::Var(v) if v == "__env")
                    && mir_expr_uses_env_cleanly(record, allowed_fields)
                    && mir_expr_uses_env_cleanly(value, allowed_fields)
            }
            MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
                mir_expr_uses_env_cleanly(expr, allowed_fields)
            }
            MirStmt::Seq(a, b) => {
                mir_stmt_uses_env_cleanly(a, allowed_fields)
                    && mir_stmt_uses_env_cleanly(b, allowed_fields)
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                mir_expr_uses_env_cleanly(cond, allowed_fields)
                    && mir_stmt_uses_env_cleanly(then_s, allowed_fields)
                    && mir_stmt_uses_env_cleanly(else_s, allowed_fields)
            }
            MirStmt::While { cond, step, body } => {
                mir_expr_uses_env_cleanly(cond, allowed_fields)
                    && step
                        .as_deref()
                        .is_none_or(|st| mir_stmt_uses_env_cleanly(st, allowed_fields))
                    && mir_stmt_uses_env_cleanly(body, allowed_fields)
            }
        }
    }

    fn collect_closure_targets_in_expr(e: &MirExpr, out: &mut BTreeSet<String>) {
        match e {
            MirExpr::MakeClosure {
                func_name,
                captures,
                ..
            } => {
                out.insert(func_name.clone());
                for (_, cv) in captures {
                    collect_closure_targets_in_expr(cv, out);
                }
            }
            MirExpr::Call { args, .. } => {
                for a in args {
                    collect_closure_targets_in_expr(a, out);
                }
            }
            MirExpr::Unary { expr, .. }
            | MirExpr::ArrayLen { array: expr }
            | MirExpr::StrLen { str_expr: expr }
            | MirExpr::RecordGet { record: expr, .. } => collect_closure_targets_in_expr(expr, out),
            MirExpr::Binary { lhs, rhs, .. }
            | MirExpr::ArrayGet {
                array: lhs,
                index: rhs,
                ..
            } => {
                collect_closure_targets_in_expr(lhs, out);
                collect_closure_targets_in_expr(rhs, out);
            }
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                collect_closure_targets_in_expr(cond, out);
                collect_closure_targets_in_expr(then_e, out);
                collect_closure_targets_in_expr(else_e, out);
            }
            MirExpr::CallClosure { closure, args, .. } => {
                collect_closure_targets_in_expr(closure, out);
                for a in args {
                    collect_closure_targets_in_expr(a, out);
                }
            }
            MirExpr::AllocArray { elems, .. } => {
                for x in elems {
                    collect_closure_targets_in_expr(x, out);
                }
            }
            MirExpr::AllocRecord { fields, .. } => {
                for (_, fv) in fields {
                    collect_closure_targets_in_expr(fv, out);
                }
            }
            _ => {}
        }
    }
    fn collect_closure_targets_in_stmt(s: &MirStmt, out: &mut BTreeSet<String>) {
        match s {
            MirStmt::Skip | MirStmt::Break | MirStmt::Continue => {}
            MirStmt::Let { init: e, .. }
            | MirStmt::Assign { value: e, .. }
            | MirStmt::Print { expr: e, .. }
            | MirStmt::ExprStmt(e)
            | MirStmt::Return(e) => collect_closure_targets_in_expr(e, out),
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                collect_closure_targets_in_expr(array, out);
                collect_closure_targets_in_expr(index, out);
                collect_closure_targets_in_expr(value, out);
            }
            MirStmt::ArrayPush { array, value }
            | MirStmt::RecordSet {
                record: array,
                value,
                ..
            } => {
                collect_closure_targets_in_expr(array, out);
                collect_closure_targets_in_expr(value, out);
            }
            MirStmt::Seq(a, b) => {
                collect_closure_targets_in_stmt(a, out);
                collect_closure_targets_in_stmt(b, out);
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                collect_closure_targets_in_expr(cond, out);
                collect_closure_targets_in_stmt(then_s, out);
                collect_closure_targets_in_stmt(else_s, out);
            }
            MirStmt::While { cond, step, body } => {
                collect_closure_targets_in_expr(cond, out);
                if let Some(st) = step {
                    collect_closure_targets_in_stmt(st, out);
                }
                collect_closure_targets_in_stmt(body, out);
            }
        }
    }
    let mut fn_edges: HashMap<String, BTreeSet<String>> = HashMap::new();
    for f in &mir.functions {
        let mut s = BTreeSet::new();
        collect_closure_targets_in_stmt(&f.body, &mut s);
        fn_edges.insert(f.name.clone(), s);
    }
    let reaches_self = |start_fn: &str| -> bool {
        let mut work: Vec<String> = fn_edges
            .get(start_fn)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        let mut vis = BTreeSet::new();
        while let Some(cur) = work.pop() {
            if cur == start_fn {
                return true;
            }
            if vis.insert(cur.clone()) {
                if let Some(nxts) = fn_edges.get(&cur) {
                    for nx in nxts {
                        work.push(nx.clone());
                    }
                }
            }
        }
        false
    };

    let mut unlifted_closures: HashMap<String, &MirFunction> = HashMap::new();
    let mut dead_closure_helpers: BTreeSet<String> = BTreeSet::new();
    for f in &mir.functions {
        let is_closure_helper = f.params.first().map(|(n, _)| n.as_str()) == Some("__env")
            && f.name != "main"
            && (f.name.starts_with("closure_fn_")
                || f.name.starts_with("rt_closure_fn_")
                || f.name.starts_with("fnwrap_")
                || f.name.starts_with("rt_fnwrap_"));
        if is_closure_helper && !direct_calls.contains(&f.name) {
            let mc = make_closure_counts.get(&f.name).copied().unwrap_or(0);
            if mc == 0 {
                dead_closure_helpers.insert(f.name.clone());
            } else if !non_var_capture_fns.contains(&f.name) && !reaches_self(&f.name) {
                let env_fields: BTreeSet<String> = match f.params.first() {
                    Some((_, MirType::Record(er))) => mir
                        .records
                        .iter()
                        .find(|r| &r.name == er)
                        .map(|r| r.fields.iter().map(|(fk, _)| fk.clone()).collect())
                        .unwrap_or_default(),
                    _ => BTreeSet::new(),
                };
                if mir_stmt_uses_env_cleanly(&f.body, &env_fields) {
                    unlifted_closures.insert(f.name.clone(), f);
                }
            }
        }
    }

    // Collect records actually referenced by retained functions & unlifted arrow bodies
    let mut live_recs = BTreeSet::new();
    let mut dc2 = BTreeSet::new();
    let mut mc2 = HashMap::new();
    let mut nv2 = BTreeSet::new();
    let empty_assigned = BTreeSet::new();
    for f in &mir.functions {
        if dead_closure_helpers.contains(&f.name) {
            continue;
        }
        if unlifted_closures.contains_key(&f.name) {
            for (_, pty) in f.params.iter().skip(1) {
                collect_mir_type_recs(pty, &mut live_recs);
            }
            collect_mir_type_recs(&f.ret_ty, &mut live_recs);
            collect_stmt_refs(
                &f.body,
                &mut dc2,
                &mut mc2,
                &mut nv2,
                &mut live_recs,
                Some(&f.name),
                &empty_assigned,
            );
        } else {
            for (_, pty) in &f.params {
                collect_mir_type_recs(pty, &mut live_recs);
            }
            collect_mir_type_recs(&f.ret_ty, &mut live_recs);
            collect_stmt_refs(
                &f.body,
                &mut dc2,
                &mut mc2,
                &mut nv2,
                &mut live_recs,
                None,
                &empty_assigned,
            );
        }
    }
    // Transitively close record field types
    let mut changed = true;
    while changed {
        changed = false;
        for r in &mir.records {
            if live_recs.contains(&r.name) {
                let before = live_recs.len();
                for (_, fty) in &r.fields {
                    collect_mir_type_recs(fty, &mut live_recs);
                }
                if live_recs.len() != before {
                    changed = true;
                }
            }
        }
    }

    // Build collision-free `rec_name_map` (reserving valid non-keyword user record names first, then keywords & compiler `Cell_`/`Env_`/`AnonRec_`)
    let mut used_rec_names = BTreeSet::new();
    let mut rec_name_map: HashMap<String, String> = HashMap::new();
    for r in &mir.records {
        if live_recs.contains(&r.name) && !is_js_keyword_or_reserved_ident(&r.name) {
            used_rec_names.insert(r.name.clone());
            rec_name_map.insert(r.name.clone(), r.name.clone());
        }
    }
    for r in &mir.records {
        if live_recs.contains(&r.name) && is_js_keyword_or_reserved_ident(&r.name) {
            let base = unreserve_rec_name(&r.name);
            let uniq = alloc_unique_js_ident(&base, &mut used_rec_names);
            rec_name_map.insert(r.name.clone(), uniq);
        }
    }

    // Build collision-free `fn_name_map` (reserving valid non-keyword user function names first, then keywords & compiler `__*` helpers)
    let mut top_fn_names = BTreeSet::new();
    let mut fn_name_map: HashMap<String, String> = HashMap::new();
    for f in &mir.functions {
        if unlifted_closures.contains_key(&f.name) || dead_closure_helpers.contains(&f.name) {
            continue;
        }
        if !is_js_keyword_or_reserved_ident(&f.name) {
            top_fn_names.insert(f.name.clone());
            fn_name_map.insert(f.name.clone(), f.name.clone());
        }
    }
    for f in &mir.functions {
        if unlifted_closures.contains_key(&f.name) || dead_closure_helpers.contains(&f.name) {
            continue;
        }
        if is_js_keyword_or_reserved_ident(&f.name) {
            let raw_base = unreserve_fn_or_var_name(&f.name);
            let base = if is_js_keyword_or_reserved_ident(&raw_base) {
                format!("rt_fn_{raw_base}")
            } else {
                raw_base
            };
            let uniq = alloc_unique_js_ident(&base, &mut top_fn_names);
            fn_name_map.insert(f.name.clone(), uniq);
        }
    }

    // Build per-record collision-free `field_name_map` (preserving valid non-reserved JS field names
    // first, and renaming lexer keywords or `__proto__` / `__*` fields without collisions!)
    let mut field_name_map: HashMap<(String, String), String> = HashMap::new();
    for r in &mir.records {
        let mut used_flds = BTreeSet::new();
        for (fnm, _) in &r.fields {
            if !is_forbidden_js_record_field(fnm) {
                used_flds.insert(fnm.clone());
                field_name_map.insert((r.name.clone(), fnm.clone()), fnm.clone());
            }
        }
        for (fnm, _) in &r.fields {
            if is_forbidden_js_record_field(fnm) {
                let stem = unreserve_record_field_base(fnm);
                let uniq = alloc_unique_js_ident(&stem, &mut used_flds);
                field_name_map.insert((r.name.clone(), fnm.clone()), uniq);
            }
        }
    }

    let empty_assigned_top = BTreeSet::new();
    let decomp_env = JsDecompEnv {
        rec_field_types: &rec_field_types,
        rec_name_map: &rec_name_map,
        field_name_map: &field_name_map,
        fn_name_map: &fn_name_map,
        fn_sigs: &fn_sigs,
        unlifted_closures: &unlifted_closures,
        assigned_in_cur_fn: &empty_assigned_top,
    };

    let mut out = String::with_capacity(4096);
    let live_rec_map: HashMap<String, (&String, &RecordDef)> = mir
        .records
        .iter()
        .filter(|r| live_recs.contains(&r.name))
        .map(|r| (r.name.clone(), (rec_name_map.get(&r.name).unwrap(), r)))
        .collect();
    // Topologically sort `type <Name> = { ... };` aliases so nested/boxed record dependencies
    // (`InnerZ` before `AppleOuter`, `Zebra` before `RtCell_Rec_5_Zebra`) always precede dependents,
    // breaking ties deterministically by alphabetical `js_name` (`[HIGH-C-R7-02]`)!
    let mut rec_deps: HashMap<String, BTreeSet<String>> = HashMap::new();
    for (mir_rname, (_, rdef)) in &live_rec_map {
        let mut deps = BTreeSet::new();
        for (_, fty) in &rdef.fields {
            let mut f_recs = BTreeSet::new();
            collect_mir_type_recs(fty, &mut f_recs);
            for d in f_recs {
                if &d != mir_rname && live_rec_map.contains_key(&d) {
                    deps.insert(d);
                }
            }
        }
        rec_deps.insert(mir_rname.clone(), deps);
    }
    let mut emitted_mir_recs = BTreeSet::new();
    let mut sorted_recs: Vec<(&String, &RecordDef)> = Vec::with_capacity(live_rec_map.len());
    while sorted_recs.len() < live_rec_map.len() {
        let mut ready: Vec<(&String, &String, &RecordDef)> = live_rec_map
            .iter()
            .filter(|(mr, _)| !emitted_mir_recs.contains(*mr))
            .filter(|(mr, _)| {
                rec_deps
                    .get(*mr)
                    .is_none_or(|ds| ds.iter().all(|d| emitted_mir_recs.contains(d)))
            })
            .map(|(mr, (jn, rd))| (mr, *jn, *rd))
            .collect();
        if ready.is_empty() {
            // Cyclic fallback (alphabetical by `js_name`)
            let mut rem: Vec<(&String, &String, &RecordDef)> = live_rec_map
                .iter()
                .filter(|(mr, _)| !emitted_mir_recs.contains(*mr))
                .map(|(mr, (jn, rd))| (mr, *jn, *rd))
                .collect();
            rem.sort_by(|a, b| a.1.cmp(b.1));
            for (mr, jn, rd) in rem {
                emitted_mir_recs.insert(mr.clone());
                sorted_recs.push((jn, rd));
            }
            break;
        }
        ready.sort_by(|a, b| a.1.cmp(b.1));
        let (pick_mr, pick_jn, pick_rd) = ready[0];
        emitted_mir_recs.insert(pick_mr.clone());
        sorted_recs.push((pick_jn, pick_rd));
    }
    let emitted_any_rec = !sorted_recs.is_empty();
    for (js_name, r) in sorted_recs {
        if r.fields.is_empty() {
            let _ = writeln!(out, "type {js_name} = {{}};");
        } else {
            let flds: Vec<String> = r
                .fields
                .iter()
                .map(|(fnm, fty)| {
                    let jfnm = resolve_js_field_name(&field_name_map, &r.name, fnm);
                    format!("{jfnm}: {}", emit_mir_type_as_js(fty, &rec_name_map))
                })
                .collect();
            let _ = writeln!(out, "type {js_name} = {{ {} }};", flds.join(", "));
        }
    }
    if emitted_any_rec {
        out.push('\n');
    }

    for f in &mir.functions {
        if unlifted_closures.contains_key(&f.name) || dead_closure_helpers.contains(&f.name) {
            continue;
        }
        let mut used_names = top_fn_names.clone();
        let mut var_map = HashMap::new();
        let empty_cap_map = HashMap::new();
        let mut params = Vec::with_capacity(f.params.len());
        for (pname, pty) in &f.params {
            let p_stem = strip_mir_local_stem(pname, true);
            let p_js = alloc_unique_js_ident(&p_stem, &mut used_names);
            var_map.insert(pname.clone(), p_js.clone());
            params.push(format!(
                "{p_js}: {}",
                emit_mir_type_as_js(pty, &rec_name_map)
            ));
        }
        let js_fn_name = fn_name_map.get(&f.name).unwrap();
        let _ = writeln!(
            out,
            "function {js_fn_name}({}): {} {{",
            params.join(", "),
            emit_mir_type_as_js(&f.ret_ty, &rec_name_map)
        );
        let cleaned_body = if f.ret_ty == MirType::Unit {
            strip_trailing_unit_return(&f.body)
        } else {
            f.body.clone()
        };
        let mut assigned_in_f_top = BTreeSet::new();
        collect_assigned_vars_in_mir_stmt(&cleaned_body, &mut assigned_in_f_top);
        let fn_env = JsDecompEnv {
            assigned_in_cur_fn: &assigned_in_f_top,
            ..decomp_env
        };
        emit_mir_stmt_as_js(
            &cleaned_body,
            &fn_env,
            &mut var_map,
            &empty_cap_map,
            &mut used_names,
            &f.ret_ty,
            &mut out,
            4,
        );
        out.push_str("}\n\n");
    }

    let parsed = parse_program(&out)?;
    typecheck_program(&parsed)?;
    Ok((out, fn_name_map, rec_name_map))
}

fn mir_stmt_has_top_break(s: &MirStmt) -> bool {
    match s {
        MirStmt::Break => true,
        MirStmt::Seq(a, b) => mir_stmt_has_top_break(a) || mir_stmt_has_top_break(b),
        MirStmt::If { then_s, else_s, .. } => {
            mir_stmt_has_top_break(then_s) || mir_stmt_has_top_break(else_s)
        }
        MirStmt::While { .. } => false,
        _ => false,
    }
}

/// Strict ECMA-334 §12.23 C# constant-bool evaluator (NO short-circuiting over non-constant runtime subexpressions!).
fn cs_const_bool_eval(e: &MirExpr) -> Option<bool> {
    match e {
        MirExpr::BoolLit(b) => Some(*b),
        MirExpr::Unary {
            op: UnOp::Not,
            expr,
        } => cs_const_bool_eval(expr).map(|b| !b),
        MirExpr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let l = cs_const_bool_eval(lhs)?;
            let r = cs_const_bool_eval(rhs)?;
            Some(l && r)
        }
        MirExpr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            let l = cs_const_bool_eval(lhs)?;
            let r = cs_const_bool_eval(rhs)?;
            Some(l || r)
        }
        MirExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => Some(cs_const_bool_eval(lhs)? == cs_const_bool_eval(rhs)?),
        MirExpr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } => Some(cs_const_bool_eval(lhs)? != cs_const_bool_eval(rhs)?),
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            let c = cs_const_bool_eval(cond)?;
            let t = cs_const_bool_eval(then_e)?;
            let f = cs_const_bool_eval(else_e)?;
            Some(if c { t } else { f })
        }
        _ => None,
    }
}

fn cs_stmt_roslyn_definitely_returns(s: &MirStmt) -> bool {
    match s {
        MirStmt::Return(_) => true,
        MirStmt::Seq(a, b) => {
            cs_stmt_roslyn_definitely_returns(a) || cs_stmt_roslyn_definitely_returns(b)
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => match cs_const_bool_eval(cond) {
            Some(true) => cs_stmt_roslyn_definitely_returns(then_s),
            Some(false) => cs_stmt_roslyn_definitely_returns(else_s),
            None => {
                cs_stmt_roslyn_definitely_returns(then_s)
                    && cs_stmt_roslyn_definitely_returns(else_s)
            }
        },
        MirStmt::While { cond, body, .. } => {
            cs_const_bool_eval(cond) == Some(true) && !mir_stmt_has_top_break(body)
        }
        _ => false,
    }
}

pub(crate) fn js_mir_stmt_definitely_returns(s: &MirStmt) -> bool {
    match s {
        MirStmt::Return(_) => true,
        MirStmt::Seq(a, b) => {
            js_mir_stmt_definitely_returns(a) || js_mir_stmt_definitely_returns(b)
        }
        MirStmt::If { then_s, else_s, .. } => {
            js_mir_stmt_definitely_returns(then_s) && js_mir_stmt_definitely_returns(else_s)
        }
        MirStmt::While {
            cond: MirExpr::BoolLit(true),
            body,
            ..
        } => !mir_stmt_has_top_break(body),
        _ => false,
    }
}

fn synthesize_probe_mir_arg(
    ty: &MirType,
    recs: &mut Vec<RecordDef>,
    extra_fns: &mut Vec<MirFunction>,
    variant: usize,
    depth: usize,
) -> Option<MirExpr> {
    if depth > 6 {
        return None;
    }
    match ty {
        MirType::Num => Some(MirExpr::NumLit(match variant % 3 {
            0 => 0.0,
            1 => 3.5,
            _ => -7.0,
        })),
        MirType::Bool => Some(MirExpr::BoolLit(variant.is_multiple_of(2))),
        MirType::Str => Some(MirExpr::StrLit(match variant % 3 {
            0 => String::new(),
            1 => "alpha".to_string(),
            _ => "xy".to_string(),
        })),
        MirType::Unit => Some(MirExpr::UnitLit),
        MirType::Array(inner) => {
            if variant.is_multiple_of(2) {
                Some(MirExpr::AllocArray {
                    elem_ty: (**inner).clone(),
                    elems: Vec::new(),
                })
            } else {
                let el = synthesize_probe_mir_arg(inner, recs, extra_fns, variant, depth + 1)?;
                Some(MirExpr::AllocArray {
                    elem_ty: (**inner).clone(),
                    elems: vec![el],
                })
            }
        }
        MirType::Record(rname) => {
            let fields_schema = recs.iter().find(|r| &r.name == rname)?.fields.clone();
            let mut flds = Vec::with_capacity(fields_schema.len());
            for (fk, ft) in &fields_schema {
                flds.push((
                    fk.clone(),
                    synthesize_probe_mir_arg(ft, recs, extra_fns, variant, depth + 1)?,
                ));
            }
            Some(MirExpr::AllocRecord {
                record_name: rname.clone(),
                fields: flds,
            })
        }
        MirType::Closure { params, ret } => {
            let env_name = "__ProbeEmptyEnv".to_string();
            if !recs.iter().any(|r| r.name == env_name) {
                recs.push(RecordDef {
                    name: env_name.clone(),
                    fields: Vec::new(),
                });
            }
            let fn_name = format!("__probe_clo_{}_{}", extra_fns.len(), variant);
            let mut mparams = vec![("__env".to_string(), MirType::Record(env_name.clone()))];
            for (idx, pt) in params.iter().enumerate() {
                mparams.push((format!("pa_{idx}"), pt.clone()));
            }
            let ret_val = synthesize_probe_mir_arg(ret, recs, extra_fns, variant, depth + 1)?;
            extra_fns.push(MirFunction {
                name: fn_name.clone(),
                params: mparams,
                ret_ty: (**ret).clone(),
                body: MirStmt::Return(ret_val),
            });
            Some(MirExpr::MakeClosure {
                func_name: fn_name,
                env_record: env_name,
                captures: Vec::new(),
                param_types: params.clone(),
                ret_type: (**ret).clone(),
            })
        }
    }
}

fn wrap_probe_call_as_num_main(
    base_prog: &MirProgram,
    extra_recs: Vec<RecordDef>,
    extra_fns: Vec<MirFunction>,
    target_fn: &str,
    args: Vec<MirExpr>,
    ret_ty: &MirType,
) -> MirProgram {
    let mut cloned = base_prog.clone();
    cloned.records = extra_recs;
    for f in &mut cloned.functions {
        if f.name == "main" {
            f.name = "__orig_main_saved__".to_string();
        }
    }
    cloned.functions.extend(extra_fns);
    let call_expr = MirExpr::Call {
        callee: target_fn.to_string(),
        args,
    };
    let body = match ret_ty {
        MirType::Num => MirStmt::Return(call_expr),
        MirType::Bool => MirStmt::Return(MirExpr::Ternary {
            cond: Box::new(call_expr),
            then_e: Box::new(MirExpr::NumLit(1.0)),
            else_e: Box::new(MirExpr::NumLit(0.0)),
        }),
        MirType::Str => MirStmt::Return(MirExpr::StrLen {
            str_expr: Box::new(call_expr),
        }),
        MirType::Array(_) => MirStmt::Return(MirExpr::ArrayLen {
            array: Box::new(call_expr),
        }),
        MirType::Unit => MirStmt::Seq(
            Box::new(MirStmt::ExprStmt(call_expr)),
            Box::new(MirStmt::Return(MirExpr::NumLit(0.0))),
        ),
        MirType::Record(rname) => {
            // Project & combine scalar fields of returned record so field values are observed!
            let mut acc_expr = MirExpr::NumLit(1.0);
            if let Some(rd) = cloned.records.iter().find(|r| &r.name == rname) {
                for (fk, ft) in &rd.fields {
                    let fg = MirExpr::RecordGet {
                        record: Box::new(MirExpr::Var("__probe_res".to_string())),
                        record_name: rname.clone(),
                        field: fk.clone(),
                        field_ty: ft.clone(),
                    };
                    let term = match ft {
                        MirType::Num => Some(fg),
                        MirType::Bool => Some(MirExpr::Ternary {
                            cond: Box::new(fg),
                            then_e: Box::new(MirExpr::NumLit(1.0)),
                            else_e: Box::new(MirExpr::NumLit(0.0)),
                        }),
                        MirType::Str => Some(MirExpr::StrLen {
                            str_expr: Box::new(fg),
                        }),
                        MirType::Array(_) => Some(MirExpr::ArrayLen {
                            array: Box::new(fg),
                        }),
                        _ => None,
                    };
                    if let Some(t) = term {
                        acc_expr = MirExpr::Binary {
                            op: BinOp::Add,
                            lhs: Box::new(acc_expr),
                            rhs: Box::new(t),
                        };
                    }
                }
            }
            MirStmt::Seq(
                Box::new(MirStmt::Let {
                    name: "__probe_res".to_string(),
                    ty: ret_ty.clone(),
                    init: call_expr,
                }),
                Box::new(MirStmt::Return(acc_expr)),
            )
        }
        MirType::Closure { params, ret } => {
            let mut clo_args = Vec::with_capacity(params.len());
            let mut can_call = true;
            for pt in params {
                if let Some(ca) =
                    synthesize_probe_mir_arg(pt, &mut cloned.records, &mut cloned.functions, 0, 0)
                {
                    clo_args.push(ca);
                } else {
                    can_call = false;
                    break;
                }
            }
            let bind_clo = MirStmt::Let {
                name: "__probe_res".to_string(),
                ty: ret_ty.clone(),
                init: call_expr,
            };
            if can_call {
                let c1 = MirExpr::CallClosure {
                    closure: Box::new(MirExpr::Var("__probe_res".to_string())),
                    args: clo_args.clone(),
                    ret_type: (**ret).clone(),
                };
                let c2 = MirExpr::CallClosure {
                    closure: Box::new(MirExpr::Var("__probe_res".to_string())),
                    args: clo_args,
                    ret_type: (**ret).clone(),
                };
                let obs = match ret.as_ref() {
                    MirType::Num => MirStmt::Return(MirExpr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(c1),
                        rhs: Box::new(c2),
                    }),
                    MirType::Bool => MirStmt::Return(MirExpr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(MirExpr::Ternary {
                            cond: Box::new(c1),
                            then_e: Box::new(MirExpr::NumLit(1.0)),
                            else_e: Box::new(MirExpr::NumLit(0.0)),
                        }),
                        rhs: Box::new(MirExpr::Ternary {
                            cond: Box::new(c2),
                            then_e: Box::new(MirExpr::NumLit(2.0)),
                            else_e: Box::new(MirExpr::NumLit(0.0)),
                        }),
                    }),
                    MirType::Str => MirStmt::Return(MirExpr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(MirExpr::StrLen {
                            str_expr: Box::new(c1),
                        }),
                        rhs: Box::new(MirExpr::StrLen {
                            str_expr: Box::new(c2),
                        }),
                    }),
                    MirType::Array(_) => MirStmt::Return(MirExpr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(MirExpr::ArrayLen {
                            array: Box::new(c1),
                        }),
                        rhs: Box::new(MirExpr::ArrayLen {
                            array: Box::new(c2),
                        }),
                    }),
                    MirType::Unit => MirStmt::Seq(
                        Box::new(MirStmt::ExprStmt(c1)),
                        Box::new(MirStmt::Seq(
                            Box::new(MirStmt::ExprStmt(c2)),
                            Box::new(MirStmt::Return(MirExpr::NumLit(1.0))),
                        )),
                    ),
                    _ => MirStmt::Seq(
                        Box::new(MirStmt::ExprStmt(c1)),
                        Box::new(MirStmt::Return(MirExpr::NumLit(1.0))),
                    ),
                };
                MirStmt::Seq(Box::new(bind_clo), Box::new(obs))
            } else {
                MirStmt::Seq(
                    Box::new(bind_clo),
                    Box::new(MirStmt::Return(MirExpr::NumLit(1.0))),
                )
            }
        }
    };
    cloned.functions.push(MirFunction {
        name: "main".to_string(),
        params: Vec::new(),
        ret_ty: MirType::Num,
        body,
    });
    cloned
}

fn verify_paste_back_all_functions(
    mir: &MirProgram,
    re_mir: &MirProgram,
    fn_name_map: &HashMap<String, String>,
) -> Result<(), String> {
    for seed in [0x1111_2222u64, 0x3333_4444u64] {
        let cfg = crate::ir::EvalConfig {
            seed,
            ..crate::ir::EvalConfig::default()
        };
        let s_orig = crate::ir::interpret_mir(mir, cfg);
        let s_re = crate::ir::interpret_mir(re_mir, cfg);
        if matches!(s_orig.status, crate::ir::ExecStatus::Crashed(_))
            || matches!(s_re.status, crate::ir::ExecStatus::Crashed(_))
            || !crate::ir::rattle_refines(&s_orig, &s_re)
            || !crate::ir::rattle_refines(&s_re, &s_orig)
        {
            return Err("PasteBackSemanticMismatch(main)".to_string());
        }
    }
    // Also probe every non-`main` top-level function on 3 deterministic typed argument vectors!
    for f in &mir.functions {
        if f.name == "main" || f.params.first().map(|(n, _)| n.as_str()) == Some("__env") {
            continue;
        }
        let Some(js_fn_name) = fn_name_map.get(&f.name) else {
            continue;
        };
        let Some(re_fn) = re_mir.functions.iter().find(|rf| &rf.name == js_fn_name) else {
            return Err(format!(
                "PasteBackMissingExportedFunction: '{}' -> '{js_fn_name}'",
                f.name
            ));
        };
        if re_fn.params.len() != f.params.len() {
            return Err(format!("PasteBackArityMismatch on '{}'", f.name));
        }
        for variant in 0..3usize {
            let mut orig_recs = mir.records.clone();
            let mut orig_extra_fns = Vec::new();
            let orig_args: Option<Vec<MirExpr>> = f
                .params
                .iter()
                .map(|(_, pt)| {
                    synthesize_probe_mir_arg(pt, &mut orig_recs, &mut orig_extra_fns, variant, 0)
                })
                .collect();
            let mut re_recs = re_mir.records.clone();
            let mut re_extra_fns = Vec::new();
            let re_args: Option<Vec<MirExpr>> = re_fn
                .params
                .iter()
                .map(|(_, pt)| {
                    synthesize_probe_mir_arg(pt, &mut re_recs, &mut re_extra_fns, variant, 0)
                })
                .collect();
            if let (Some(oa), Some(ra)) = (orig_args, re_args) {
                let p_orig = wrap_probe_call_as_num_main(
                    mir,
                    orig_recs,
                    orig_extra_fns,
                    &f.name,
                    oa,
                    &f.ret_ty,
                );
                let p_re = wrap_probe_call_as_num_main(
                    re_mir,
                    re_recs,
                    re_extra_fns,
                    js_fn_name,
                    ra,
                    &re_fn.ret_ty,
                );
                let cfg = crate::ir::EvalConfig {
                    seed: 0x5555_6666u64 + (variant as u64),
                    max_steps: 50_000,
                    ..crate::ir::EvalConfig::default()
                };
                let s_orig = crate::ir::interpret_mir(&p_orig, cfg);
                let s_re = crate::ir::interpret_mir(&p_re, cfg);
                if matches!(s_orig.status, crate::ir::ExecStatus::Crashed(_))
                    || matches!(s_re.status, crate::ir::ExecStatus::Crashed(_))
                    || !crate::ir::rattle_refines(&s_orig, &s_re)
                {
                    return Err(format!(
                        "PasteBackHelperSemanticMismatch on '{}': {:?} vs {:?}",
                        f.name, s_orig, s_re
                    ));
                }
            }
        }
    }
    Ok(())
}

fn strip_comments_preserving_code_lines(
    lf_src: &str,
    lang: babel_js_roundtrip_verify::invisible::SourceLang,
) -> Result<String, String> {
    use babel_js_roundtrip_verify::invisible::{classify_source_bytes_for_lang, ByteRole};
    let roles = classify_source_bytes_for_lang(lf_src, lang);
    let bytes = lf_src.as_bytes();
    let is_word_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut out_lines: Vec<String> = Vec::new();
    let mut line_start = 0usize;
    while line_start < bytes.len() {
        let mut line_end = line_start;
        while line_end < bytes.len() && bytes[line_end] != b'\n' {
            line_end += 1;
        }
        let had_comment_or_ws_only = (line_start..line_end).all(|k| {
            roles.get(k).copied() == Some(ByteRole::Comment) || bytes[k].is_ascii_whitespace()
        });
        let had_any_comment =
            (line_start..line_end).any(|k| roles.get(k).copied() == Some(ByteRole::Comment));
        if had_any_comment && had_comment_or_ws_only {
            // Pure comment line (`// ...` or `/* ... */`): elide line completely!
        } else if !had_any_comment {
            out_lines.push(lf_src[line_start..line_end].to_string());
        } else {
            // `[R37-A-HIGH-01]`: Collapse comment spans cleanly without shifting indentation or
            // introducing interior multi-spaces (`[[maybe_unused]] /* c */ double` -> `[[maybe_unused]] double`).
            let mut line_buf: Vec<u8> = Vec::with_capacity(line_end - line_start);
            let mut k = line_start;
            while k < line_end {
                if roles.get(k).copied() == Some(ByteRole::Comment) {
                    while k < line_end && roles.get(k).copied() == Some(ByteRole::Comment) {
                        k += 1;
                    }
                    // Skip horizontal whitespace immediately after the comment if the line already ends
                    // in whitespace (prevents `/* c */ double` from turning into two spaces or leading pad!)
                    let prev_is_ws_or_bol = line_buf.last().is_none_or(u8::is_ascii_whitespace);
                    if prev_is_ws_or_bol {
                        while k < line_end && bytes[k] == b' ' {
                            k += 1;
                        }
                    } else if let (Some(&prev_b), Some(&next_b)) = (line_buf.last(), bytes.get(k)) {
                        if !next_b.is_ascii_whitespace()
                            && ((is_word_byte(prev_b) && is_word_byte(next_b))
                                || matches!(
                                    (prev_b, next_b),
                                    (b'/', b'/')
                                        | (b'/', b'*')
                                        | (b'+', b'+')
                                        | (b'-', b'-')
                                        | (b'<', b'<')
                                        | (b'>', b'>')
                                        | (b':', b':')
                                        | (b'=', b'=')
                                ))
                        {
                            line_buf.push(b' ');
                        }
                    }
                } else {
                    line_buf.push(bytes[k]);
                    k += 1;
                }
            }
            while line_buf.last() == Some(&b' ') {
                line_buf.pop();
            }
            let ls =
                String::from_utf8(line_buf).map_err(|e| format!("TargetCommentStripUtf8: {e}"))?;
            if !ls.trim().is_empty() {
                out_lines.push(ls);
            }
        }
        line_start = if line_end < bytes.len() {
            line_end + 1
        } else {
            line_end
        };
    }
    let mut joined = out_lines.join("\n");
    if !joined.is_empty() {
        joined.push('\n');
    }
    Ok(joined)
}

fn normalize_and_strip_all_target_comments_for_decompile(
    raw_src: &str,
    is_csharp: bool,
) -> Result<String, String> {
    use babel_js_roundtrip_verify::invisible::{
        audit_invisible_characters_for_lang, classify_source_bytes_for_lang, SourceLang,
    };
    let lang = if is_csharp {
        SourceLang::CSharp13
    } else {
        SourceLang::Cpp20
    };
    // 1. Audit invisible characters, bare CR, rogue preprocessor/splices, and strict Dyck on raw input first!
    let raw_roles = classify_source_bytes_for_lang(raw_src, lang);
    let inv =
        audit_invisible_characters_for_lang("target_origin", raw_src, &raw_roles, lang, false);
    if let Some(v) = inv.violations.first() {
        return Err(format!("TargetOriginInvisibleViolation: {}", v.detail));
    }
    babel_js_roundtrip_verify::net_outline::verify_no_rogue_preprocessor_or_splice(
        raw_src, &raw_roles, lang,
    )?;
    babel_js_roundtrip_verify::net_outline::verify_strict_dyck_balance(
        "target_origin",
        raw_src,
        &raw_roles,
        false,
    )?;

    // 2. Strip leading UTF-8 BOM (`\u{FEFF}`) and normalize CRLF -> LF, then strip all `Comment` spans
    //    and match the canonical runtime header (`CPP_RUNTIME_PRELUDE` / `CSHARP_RUNTIME_HEADER`) line-by-line
    //    modulo leading/trailing indentation!
    let no_bom = raw_src.strip_prefix('\u{FEFF}').unwrap_or(raw_src);
    let lf_norm = no_bom.replace("\r\n", "\n");
    let stripped_src = strip_comments_preserving_code_lines(&lf_norm, lang)?;
    let canon_header = if is_csharp {
        CSHARP_RUNTIME_HEADER
    } else {
        CPP_RUNTIME_PRELUDE
    };
    let stripped_canon = strip_comments_preserving_code_lines(canon_header, lang)?;
    let canon_lines: Vec<&str> = stripped_canon
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let src_non_empty: Vec<&str> = stripped_src
        .lines()
        .filter(|l| !l.trim().is_empty())
        .collect();
    if src_non_empty.len() < canon_lines.len()
        || !src_non_empty[..canon_lines.len()]
            .iter()
            .zip(&canon_lines)
            .all(|(a, b)| {
                a.split_whitespace().collect::<Vec<_>>() == b.split_whitespace().collect::<Vec<_>>()
            })
    {
        return Err(
            "UnexpectedLiveCodeBeforeRuntimeHeader: runtime prelude/header mismatch".to_string(),
        );
    }
    let after_lines = &src_non_empty[canon_lines.len()..];
    let after_joined = after_lines.join("\n");
    let mut out = String::with_capacity(canon_header.len() + after_joined.len() + 2);
    out.push_str(canon_header);
    if !canon_header.ends_with('\n') && !after_joined.is_empty() {
        out.push('\n');
    }
    out.push_str(&after_joined);
    out.push('\n');
    Ok(out)
}

/// Decompile a footer-less freestanding C++20 file directly into canonical Typed JS (`paste-back`),
/// enforcing invisible-character hygiene, strict Dyck balance, static typechecking, fixed-point
/// idempotence, and non-vacuous multi-seed semantic equivalence across `main` and helper functions!
pub fn paste_back_cpp_to_js(cpp_src: &str) -> Result<String, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;
    if !find_line_anchored_footer_positions_for_lang(cpp_src, SourceLang::Cpp20).is_empty() {
        return Err(
            "PasteBackRefusedFooterPresent: use reverse_cpp_to_js for BJR1-sealed files"
                .to_string(),
        );
    }
    let decomp_cpp = normalize_and_strip_all_target_comments_for_decompile(cpp_src, false)?;
    let mir = parse_emitted_cpp_to_mir(&decomp_cpp)?;
    let (canon_js, fn_name_map, _) = decompile_mir_to_canonical_js_with_maps(&mir)?;
    let parsed = parse_program(&canon_js)?;
    typecheck_program(&parsed)?;
    let re_mir = lower_to_mir(&parsed)?;
    // Enforce Pass-2 canonical JS fixed-point idempotence (`T17`)!
    let re_cpp = emit_cpp_program(&re_mir)?;
    let re_mir_2 = parse_emitted_cpp_to_mir(&re_cpp)?;
    let canon_js_2 = decompile_mir_to_canonical_js(&re_mir_2)?;
    if canon_js_2 != canon_js {
        return Err(format!(
            "PasteBackFixedPointDrift(cpp):\n--- Pass 1 ---\n{canon_js}\n--- Pass 2 ---\n{canon_js_2}"
        ));
    }
    verify_paste_back_all_functions(&mir, &re_mir, &fn_name_map)?;
    Ok(canon_js)
}

/// Decompile a footer-less self-contained C# 13 file directly into canonical Typed JS (`paste-back`),
/// enforcing invisible-character hygiene, strict Dyck balance, static typechecking, fixed-point
/// idempotence, and non-vacuous multi-seed semantic equivalence across `main` and helper functions!
pub fn paste_back_csharp_to_js(cs_src: &str) -> Result<String, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;
    if !find_line_anchored_footer_positions_for_lang(cs_src, SourceLang::CSharp13).is_empty() {
        return Err(
            "PasteBackRefusedFooterPresent: use reverse_csharp_to_js for BJR1-sealed files"
                .to_string(),
        );
    }
    let decomp_cs = normalize_and_strip_all_target_comments_for_decompile(cs_src, true)?;
    let mir = parse_emitted_csharp_to_mir(&decomp_cs)?;
    let (canon_js, fn_name_map, _) = decompile_mir_to_canonical_js_with_maps(&mir)?;
    let parsed = parse_program(&canon_js)?;
    typecheck_program(&parsed)?;
    let re_mir = lower_to_mir(&parsed)?;
    // Enforce Pass-2 canonical JS fixed-point idempotence (`T17`)!
    let re_cs = emit_csharp_program(&re_mir)?;
    let re_mir_2 = parse_emitted_csharp_to_mir(&re_cs)?;
    let canon_js_2 = decompile_mir_to_canonical_js(&re_mir_2)?;
    if canon_js_2 != canon_js {
        return Err(
            "PasteBackFixedPointDrift(cs): Pass-2 canonical JS differed from Pass-1".to_string(),
        );
    }
    verify_paste_back_all_functions(&mir, &re_mir, &fn_name_map)?;
    Ok(canon_js)
}

/// Convert ANY valid C++20 source (`cpp_bytes`: either `BJR1`-sealed `.cpp` OR native/footer-less
/// `.cpp` with comments, CRLF, or UTF-8 BOM) into coupled Typed JS, hard-gated so reversing back to
/// C++20 reproduces `cpp_bytes` **byte-for-byte (`[u8] == [u8]`)**!
pub fn convert_cpp_to_js_roundtrip(
    cpp_bytes: &[u8],
    z3_path: Option<&Path>,
) -> Result<Vec<u8>, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;

    let cpp_utf8 =
        std::str::from_utf8(cpp_bytes).map_err(|e| format!("InvalidUtf8CppSource: {e}"))?;
    let cpp_live_view: std::borrow::Cow<'_, str> =
        if !find_line_anchored_footer_positions_for_lang(cpp_utf8, SourceLang::Cpp20).is_empty() {
            // Validate `BJR1` seal & live-body re-emit lock unconditionally!
            let env = split_and_parse_footer(cpp_utf8)?;
            let js_bytes = reverse_cpp_to_js(cpp_utf8, z3_path)?;
            // `[R36-B-CRIT-01]`: Only return unwrapped `js_bytes` when `reverse_js_to_cpp(&js_bytes, z3_path)`
            // reproduces `cpp_bytes` byte-for-byte under the caller's `z3_path`; otherwise (e.g. `tier=baseline`
            // input when `z3_path.is_some()`), wrap `cpp_bytes` losslessly in `BJC1` (`origin-cpp20`)!
            if let Ok(re_cpp) = reverse_js_to_cpp(&js_bytes, z3_path) {
                if re_cpp.as_slice() == cpp_bytes {
                    return Ok(js_bytes);
                }
            }
            std::borrow::Cow::Owned(env.live_body)
        } else {
            std::borrow::Cow::Borrowed(cpp_utf8)
        };

    let cst = lex_target_lossless_cst(cpp_bytes, false)?;
    let decomp_view = normalize_and_strip_all_target_comments_for_decompile(&cpp_live_view, false)?;
    let live_js = paste_back_cpp_to_js(&decomp_view)?;

    let parsed_js = parse_program(&live_js)?;
    typecheck_program(&parsed_js)?;
    let js_mir = lower_to_mir(&parsed_js)?;
    let mut allowlist = BTreeSet::new();
    allowlist.insert("host.console.log".to_string());
    let _ = verify_axioms_against_allowlist(&js_mir, &allowlist)?;

    let pools = MirCoupledPools::from_target_coupled_mir(&js_mir);
    let payload = encode_magic_cst_payload(b"BJC1", &cst, &pools, &js_mir.required_axioms)?;
    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(cpp_bytes),
        live_target_sha256: sha256_bytes(live_js.as_bytes()),
        payload_sha256: sha256_bytes(&payload),
        target_lang: "origin-cpp20".to_string(),
        opt_tier: "paste-back".to_string(),
        allowed_axioms: js_mir.required_axioms.clone(),
        crlf_mode: cst.crlf_mode,
        has_bom: cst.has_bom,
        validator_logic_version: 2,
    };
    let seal = seal_inputs.compute_seal_sha256()?;
    let js_artifact =
        format_roundtrip_artifact(&live_js, "origin-cpp20", "paste-back", &seal, &payload);
    let out_bytes = js_artifact.into_bytes();

    // Mandatory `C++20 -> JS -> C++20` source byte-identity self-gate (`[u8] == [u8]`):
    let recovered_cpp = reverse_js_to_cpp(&out_bytes, z3_path)?;
    if recovered_cpp.as_slice() != cpp_bytes {
        return Err(format!(
            "CppOriginSourceByteIdentityGateFailed: orig_cpp={} bytes != recovered_cpp={} bytes",
            cpp_bytes.len(),
            recovered_cpp.len()
        ));
    }
    Ok(out_bytes)
}

/// Reverse a coupled JS artifact (`target=origin-cpp20` `BJC1`) back to exact original C++20 bytes
/// (`[u8] == [u8]`), or convert plain JS bytes to round-trip C++20 bytes.
pub fn reverse_js_to_cpp(js_bytes: &[u8], z3_path: Option<&Path>) -> Result<Vec<u8>, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;

    let js_utf8 = std::str::from_utf8(js_bytes).map_err(|e| format!("InvalidUtf8Js: {e}"))?;
    if find_line_anchored_footer_positions_for_lang(js_utf8, SourceLang::Js).is_empty() {
        return convert_js_to_cpp_roundtrip(js_bytes, z3_path).map(String::into_bytes);
    }

    let env = split_and_parse_footer(js_utf8)?;
    if env.target_lang != "origin-cpp20" || env.opt_tier != "paste-back" {
        return Err(format!(
            "TargetLangMismatch in reverse_js_to_cpp: got target='{}' tier='{}'",
            env.target_lang, env.opt_tier
        ));
    }

    // 1. Lower LIVE JS body directly to `MirProgram` (zero blind comment trust!)
    let parsed_live = parse_program(&env.live_body)?;
    typecheck_program(&parsed_live)?;
    let live_js_mir = lower_to_mir(&parsed_live)?;
    let pools = MirCoupledPools::from_target_coupled_mir(&live_js_mir);

    // 2. Decode `BJC1` payload against pools derived SOLELY from live `env.live_body`
    let (cpp_bytes, declared_axioms, crlf_mode, has_bom) =
        decode_magic_cst_payload(b"BJC1", &env.payload_bytes, &pools)?;

    // 3. Verify V2 `RoundtripSealInputs` SHA-256
    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(&cpp_bytes),
        live_target_sha256: sha256_bytes(env.live_body.as_bytes()),
        payload_sha256: sha256_bytes(&env.payload_bytes),
        target_lang: "origin-cpp20".to_string(),
        opt_tier: "paste-back".to_string(),
        allowed_axioms: declared_axioms.clone(),
        crlf_mode,
        has_bom,
        validator_logic_version: 2,
    };
    seal_inputs.verify_seal(&env.seal_bytes)?;

    // 4. Mandatory live-JS `PutGet` + canonical `BJC1` re-encoding lock
    let mut expected_axioms = live_js_mir.required_axioms.clone();
    expected_axioms.sort();
    expected_axioms.dedup();
    if declared_axioms != expected_axioms {
        return Err("Bjc1AxiomsMismatch: declared_axioms differ from live JS axioms".to_string());
    }
    let cpp_utf8 =
        std::str::from_utf8(&cpp_bytes).map_err(|e| format!("InvalidUtf8RecoveredCpp: {e}"))?;
    let cpp_live_view: std::borrow::Cow<'_, str> =
        if !find_line_anchored_footer_positions_for_lang(cpp_utf8, SourceLang::Cpp20).is_empty() {
            let inner_env = split_and_parse_footer(cpp_utf8)?;
            let _ = reverse_cpp_to_js(cpp_utf8, z3_path)?;
            std::borrow::Cow::Owned(inner_env.live_body)
        } else {
            std::borrow::Cow::Borrowed(cpp_utf8)
        };
    let decomp_view = normalize_and_strip_all_target_comments_for_decompile(&cpp_live_view, false)?;
    let re_live_js = paste_back_cpp_to_js(&decomp_view)?;
    if re_live_js != env.live_body {
        return Err(
            "LiveJsFromCppBodyTamperDetected: live JS code differs from re-decompiled C++20"
                .to_string(),
        );
    }
    let re_cst = lex_target_lossless_cst(&cpp_bytes, false)?;
    let re_payload =
        encode_magic_cst_payload(b"BJC1", &re_cst, &pools, &live_js_mir.required_axioms)?;
    if re_payload != env.payload_bytes {
        return Err("NonCanonicalBjc1Payload: payload differs from canonical encoding".to_string());
    }
    let re_full_js = format_roundtrip_artifact(
        &re_live_js,
        "origin-cpp20",
        "paste-back",
        &env.seal_bytes,
        &re_payload,
    );
    if re_full_js != js_utf8 {
        return Err("NonCanonicalOriginCppJsEnvelope".to_string());
    }

    Ok(cpp_bytes)
}

/// Convert ANY valid C# 13 source (`cs_bytes`: either `BJR1`-sealed `.cs` OR native/footer-less
/// `.cs` with comments, CRLF, or UTF-8 BOM) into coupled Typed JS, hard-gated so reversing back to
/// C# 13 reproduces `cs_bytes` **byte-for-byte (`[u8] == [u8]`)**!
pub fn convert_csharp_to_js_roundtrip(
    cs_bytes: &[u8],
    z3_path: Option<&Path>,
) -> Result<Vec<u8>, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;

    let cs_utf8 =
        std::str::from_utf8(cs_bytes).map_err(|e| format!("InvalidUtf8CsharpSource: {e}"))?;
    let cs_live_view: std::borrow::Cow<'_, str> = if !find_line_anchored_footer_positions_for_lang(
        cs_utf8,
        SourceLang::CSharp13,
    )
    .is_empty()
    {
        let env = split_and_parse_footer(cs_utf8)?;
        let js_bytes = reverse_csharp_to_js(cs_utf8, z3_path)?;
        if let Ok(re_cs) = reverse_js_to_csharp(&js_bytes, z3_path) {
            if re_cs.as_slice() == cs_bytes {
                return Ok(js_bytes);
            }
        }
        std::borrow::Cow::Owned(env.live_body)
    } else {
        std::borrow::Cow::Borrowed(cs_utf8)
    };

    let cst = lex_target_lossless_cst(cs_bytes, true)?;
    let decomp_view = normalize_and_strip_all_target_comments_for_decompile(&cs_live_view, true)?;
    let live_js = paste_back_csharp_to_js(&decomp_view)?;

    let parsed_js = parse_program(&live_js)?;
    typecheck_program(&parsed_js)?;
    let js_mir = lower_to_mir(&parsed_js)?;
    let mut allowlist = BTreeSet::new();
    allowlist.insert("host.console.log".to_string());
    let _ = verify_axioms_against_allowlist(&js_mir, &allowlist)?;

    let pools = MirCoupledPools::from_target_coupled_mir(&js_mir);
    let payload = encode_magic_cst_payload(b"BJN1", &cst, &pools, &js_mir.required_axioms)?;
    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(cs_bytes),
        live_target_sha256: sha256_bytes(live_js.as_bytes()),
        payload_sha256: sha256_bytes(&payload),
        target_lang: "origin-csharp13".to_string(),
        opt_tier: "paste-back".to_string(),
        allowed_axioms: js_mir.required_axioms.clone(),
        crlf_mode: cst.crlf_mode,
        has_bom: cst.has_bom,
        validator_logic_version: 2,
    };
    let seal = seal_inputs.compute_seal_sha256()?;
    let js_artifact =
        format_roundtrip_artifact(&live_js, "origin-csharp13", "paste-back", &seal, &payload);
    let out_bytes = js_artifact.into_bytes();

    // Mandatory `C# 13 -> JS -> C# 13` source byte-identity self-gate (`[u8] == [u8]`):
    let recovered_cs = reverse_js_to_csharp(&out_bytes, z3_path)?;
    if recovered_cs.as_slice() != cs_bytes {
        return Err(format!(
            "CsharpOriginSourceByteIdentityGateFailed: orig_cs={} bytes != recovered_cs={} bytes",
            cs_bytes.len(),
            recovered_cs.len()
        ));
    }
    Ok(out_bytes)
}

/// Reverse a coupled JS artifact (`target=origin-csharp13` `BJN1`) back to exact original C# 13 bytes
/// (`[u8] == [u8]`), or convert plain JS bytes to round-trip C# 13 bytes.
pub fn reverse_js_to_csharp(js_bytes: &[u8], z3_path: Option<&Path>) -> Result<Vec<u8>, String> {
    use babel_js_roundtrip_verify::invisible::SourceLang;
    use babel_js_roundtrip_verify::net_outline::find_line_anchored_footer_positions_for_lang;

    let js_utf8 = std::str::from_utf8(js_bytes).map_err(|e| format!("InvalidUtf8Js: {e}"))?;
    if find_line_anchored_footer_positions_for_lang(js_utf8, SourceLang::Js).is_empty() {
        return convert_js_to_csharp_roundtrip(js_bytes, z3_path).map(String::into_bytes);
    }

    let env = split_and_parse_footer(js_utf8)?;
    if env.target_lang != "origin-csharp13" || env.opt_tier != "paste-back" {
        return Err(format!(
            "TargetLangMismatch in reverse_js_to_csharp: got target='{}' tier='{}'",
            env.target_lang, env.opt_tier
        ));
    }

    // 1. Lower LIVE JS body directly to `MirProgram` (zero blind comment trust!)
    let parsed_live = parse_program(&env.live_body)?;
    typecheck_program(&parsed_live)?;
    let live_js_mir = lower_to_mir(&parsed_live)?;
    let pools = MirCoupledPools::from_target_coupled_mir(&live_js_mir);

    // 2. Decode `BJN1` payload against pools derived SOLELY from live `env.live_body`
    let (cs_bytes, declared_axioms, crlf_mode, has_bom) =
        decode_magic_cst_payload(b"BJN1", &env.payload_bytes, &pools)?;

    // 3. Verify V2 `RoundtripSealInputs` SHA-256
    let seal_inputs = RoundtripSealInputs {
        js_sha256: sha256_bytes(&cs_bytes),
        live_target_sha256: sha256_bytes(env.live_body.as_bytes()),
        payload_sha256: sha256_bytes(&env.payload_bytes),
        target_lang: "origin-csharp13".to_string(),
        opt_tier: "paste-back".to_string(),
        allowed_axioms: declared_axioms.clone(),
        crlf_mode,
        has_bom,
        validator_logic_version: 2,
    };
    seal_inputs.verify_seal(&env.seal_bytes)?;

    // 4. Mandatory live-JS `PutGet` + canonical `BJN1` re-encoding lock
    let mut expected_axioms = live_js_mir.required_axioms.clone();
    expected_axioms.sort();
    expected_axioms.dedup();
    if declared_axioms != expected_axioms {
        return Err("Bjn1AxiomsMismatch: declared_axioms differ from live JS axioms".to_string());
    }
    let cs_utf8 =
        std::str::from_utf8(&cs_bytes).map_err(|e| format!("InvalidUtf8RecoveredCsharp: {e}"))?;
    let cs_live_view: std::borrow::Cow<'_, str> = if !find_line_anchored_footer_positions_for_lang(
        cs_utf8,
        SourceLang::CSharp13,
    )
    .is_empty()
    {
        let inner_env = split_and_parse_footer(cs_utf8)?;
        let _ = reverse_csharp_to_js(cs_utf8, z3_path)?;
        std::borrow::Cow::Owned(inner_env.live_body)
    } else {
        std::borrow::Cow::Borrowed(cs_utf8)
    };
    let decomp_view = normalize_and_strip_all_target_comments_for_decompile(&cs_live_view, true)?;
    let re_live_js = paste_back_csharp_to_js(&decomp_view)?;
    if re_live_js != env.live_body {
        return Err(
            "LiveJsFromCsharpBodyTamperDetected: live JS code differs from re-decompiled C# 13"
                .to_string(),
        );
    }
    let re_cst = lex_target_lossless_cst(&cs_bytes, true)?;
    let re_payload =
        encode_magic_cst_payload(b"BJN1", &re_cst, &pools, &live_js_mir.required_axioms)?;
    if re_payload != env.payload_bytes {
        return Err("NonCanonicalBjn1Payload: payload differs from canonical encoding".to_string());
    }
    let re_full_js = format_roundtrip_artifact(
        &re_live_js,
        "origin-csharp13",
        "paste-back",
        &env.seal_bytes,
        &re_payload,
    );
    if re_full_js != js_utf8 {
        return Err("NonCanonicalOriginCsharpJsEnvelope".to_string());
    }

    Ok(cs_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cpp_and_csharp_live_decompile_and_byte_roundtrip() {
        let sample = b"// Header comment preserved!\n/* Block comment */\ntype Pt = { x: number, y: number };\nfunction addPt(p: Pt, d: number): number {\n    return (p.x + p.y) + (2 * 3) + d;\n}\nfunction main(): number {\n    const origin: Pt = { x: -0.0, y: 10 };\n    let label: string = \"ok=\" + \"42\";\n    console.log(label);\n    return addPt(origin, 26) + label.length;\n}\n";
        let cpp = convert_js_to_cpp_roundtrip(sample, None).expect("to cpp");
        let cs = convert_js_to_csharp_roundtrip(sample, None).expect("to cs");

        let rev_cpp = reverse_cpp_to_js(&cpp, None).expect("rev cpp");
        let rev_cs = reverse_csharp_to_js(&cs, None).expect("rev cs");
        assert_eq!(rev_cpp.as_slice(), sample);
        assert_eq!(rev_cs.as_slice(), sample);

        // Mutating live C++20 code (`10.0` -> `99.0`) MUST be rejected!
        let tampered_cpp = cpp.replacen("(10.0)", "(99.0)", 1);
        assert_ne!(tampered_cpp, cpp);
        assert!(reverse_cpp_to_js(&tampered_cpp, None).is_err());

        // Mutating live C# 13 code (`10.0` -> `99.0`) MUST be rejected!
        let tampered_cs = cs.replacen("(10.0)", "(99.0)", 1);
        assert_ne!(tampered_cs, cs);
        assert!(reverse_csharp_to_js(&tampered_cs, None).is_err());
    }

    #[test]
    fn test_red_team_edge_cases_angles_higher_order_and_footer_literal() {
        let tricky = b"function apply(f: (x: number) => number, v: number): number {\n    return f(v);\n}\nfunction emptyStr(flag: boolean): string {\n    if (flag) {\n        return \"// @babel-js-roundtrip-v1 \";\n    }\n    return \"\";\n}\nfunction main(): number {\n    let flags: Array<boolean> = [1 < 5, 2 <= 3, true];\n    let s: string = emptyStr(flags[0]);\n    return apply((x: number): number => { return x + 1; }, s.length);\n}\n";
        let cpp = convert_js_to_cpp_roundtrip(tricky, None).expect("tricky cpp");
        let cs = convert_js_to_csharp_roundtrip(tricky, None).expect("tricky cs");
        assert_eq!(reverse_cpp_to_js(&cpp, None).unwrap().as_slice(), tricky);
        assert_eq!(reverse_csharp_to_js(&cs, None).unwrap().as_slice(), tricky);

        // Bare CR (`\r`) and U+2028 line-separator Trojan comments MUST be rejected!
        let bare_cr = b"// comment \r evil()\nfunction main(): number { return 0; }\n";
        assert!(convert_js_to_cpp_roundtrip(bare_cr, None).is_err());
        let u2028 = "// comment \u{2028} evil()\nfunction main(): number { return 0; }\n";
        assert!(convert_js_to_cpp_roundtrip(u2028.as_bytes(), None).is_err());
    }

    #[test]
    fn test_round1_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::{RoundtripUnitInput, VerifierDoor};

        // 1. CRIT-01: Out-of-order impure RecordLit evaluates left-to-right (matching Node.js!)
        let rec_ord_js = "type Pt = { x: number, y: number };\nfunction logRet(tag: number): number {\n    console.log(tag);\n    return tag;\n}\nfunction main(): number {\n    const p: Pt = { y: logRet(1), x: logRet(2) };\n    return p.x * 10 + p.y;\n}\n";
        let p_ord = parse_program(rec_ord_js).unwrap();
        typecheck_program(&p_ord).unwrap();
        let mir_ord = lower_to_mir(&p_ord).unwrap();
        let snap_ord = crate::ir::interpret_mir(&mir_ord, crate::ir::EvalConfig::default());
        assert_eq!(
            snap_ord.stdout_lines,
            vec!["1".to_string(), "2".to_string()]
        );
        assert_eq!(snap_ord.return_val.as_deref(), Some("21"));

        // 2. CRIT-02: Void functions & closures with early `return;` and loops pass Mode B `paste-back` fixed-point!
        let void_early = "function maybePrint(flag: boolean): void {\n    if (!flag) {\n        return;\n    }\n    for (let i: number = 0; i < 2; i = i + 1) {\n        console.log(i);\n    }\n}\nfunction main(): number {\n    const fnv: (b: boolean) => void = (b: boolean): void => maybePrint(b);\n    fnv(false);\n    fnv(true);\n    return 0;\n}\n";
        let m_void = lower_to_mir(&parse_program(void_early).unwrap()).unwrap();
        let cpp_void = emit_cpp_program(&m_void).unwrap();
        let cs_void = emit_csharp_program(&m_void).unwrap();
        let pb_cpp_v = paste_back_cpp_to_js(&cpp_void).unwrap();
        let pb_cs_v = paste_back_csharp_to_js(&cs_void).unwrap();
        assert_eq!(pb_cpp_v, pb_cs_v);

        // 3. CRIT-03: User `type RtCell_Num` + mutable closure `Cell_Num` do NOT collide in `paste-back`!
        let rt_collide = "type RtCell_Num = { z: number };\nfunction main(): number {\n    let r: RtCell_Num = { z: 10 };\n    let acc: number = 20;\n    const bump: () => void = (): void => { acc = acc + r.z; };\n    bump();\n    return acc;\n}\n";
        let p_rc = parse_program(rt_collide).unwrap();
        typecheck_program(&p_rc).unwrap();
        let m_rc = lower_to_mir(&p_rc).unwrap();
        let pb_rc_cpp = paste_back_cpp_to_js(&emit_cpp_program(&m_rc).unwrap()).unwrap();
        let pb_rc_cs = paste_back_csharp_to_js(&emit_csharp_program(&m_rc).unwrap()).unwrap();
        assert_eq!(pb_rc_cpp, pb_rc_cs);

        // 4. CRIT-04 / CRITICAL-R1 / LOW-01: `\0`, `\x41`, `\u0041`, `NaN`, `Infinity`, `std::string(lit, len)`
        let esc_js = "function main(): number {\n    let s: string = \"\\0\" + \"\\x41\" + \"\\u0041\";\n    let ok: number = (NaN !== NaN && Infinity > 1000) ? 10 : 0;\n    return s.length + ok;\n}\n";
        let p_esc = parse_program(esc_js).unwrap();
        typecheck_program(&p_esc).unwrap();
        let m_esc = lower_to_mir(&p_esc).unwrap();
        let snap_esc = crate::ir::interpret_mir(&m_esc, crate::ir::EvalConfig::default());
        assert_eq!(snap_esc.return_val.as_deref(), Some("13"));
        let cpp_esc = emit_cpp_program(&m_esc).unwrap();
        let cs_esc = emit_csharp_program(&m_esc).unwrap();
        assert_eq!(
            paste_back_cpp_to_js(&cpp_esc).unwrap(),
            paste_back_csharp_to_js(&cs_esc).unwrap()
        );
        // `std::string("ATTACK_PAYLOAD", 0)` slices to `""` (len 0), and side-effecting len expr is rejected!
        let zero_len_cpp =
            cpp_esc.replace("std::string(\"\\000\", 1)", "std::string(\"ATTACK\", 0)");
        let zero_mir = parse_emitted_cpp_to_mir(&zero_len_cpp).unwrap();
        let zero_snap = crate::ir::interpret_mir(&zero_mir, crate::ir::EvalConfig::default());
        assert_eq!(zero_snap.return_val.as_deref(), Some("12"));
        let evil_len_cpp = cpp_esc.replace(
            "std::string(\"\\000\", 1)",
            "std::string(\"ok\", (std::cout << 1, 2))",
        );
        assert!(parse_emitted_cpp_to_mir(&evil_len_cpp).is_err());

        // 5. CRIT-05: `type Row = { x: number }[];` passes `VerifierDoor::verify_roundtrip_bundle`!
        let row_arr_js = b"type Row = { x: number }[];\nfunction main(): number {\n    let r: Row = [{ x: 42 }];\n    return r[0].x;\n}\n";
        let row_cpp = convert_js_to_cpp_roundtrip(row_arr_js, None).unwrap();
        let row_cs = convert_js_to_csharp_roundtrip(row_arr_js, None).unwrap();
        let row_live_cpp = split_and_parse_footer(&row_cpp).unwrap().live_body;
        let row_live_cs = split_and_parse_footer(&row_cs).unwrap().live_body;
        VerifierDoor::verify_roundtrip_bundle(
            &RoundtripUnitInput {
                rel_path: "row_arr.js",
                orig_js: row_arr_js,
                emitted_cpp: &row_cpp,
                emitted_cs: &row_cs,
                recovered_js_from_cpp: row_arr_js,
                recovered_js_from_cs: row_arr_js,
                reemitted_cpp_live_body: &row_live_cpp,
                reemitted_cs_live_body: &row_live_cs,
                cross_target_cpp_from_cs: &row_cpp,
            },
            None,
        )
        .expect("VerifierDoor must accept type Row = { x: number }[]");

        // 6. CRITICAL-R2: Unparenthesized left-associative `10.0 - 3.0 - 2.0 == 5.0` and precedence `2.0 * 3.0 + 1.0 == 7.0`!
        let seed_mir =
            lower_to_mir(&parse_program("function main(): number { return 999; }\n").unwrap())
                .unwrap();
        let authored_cpp = emit_cpp_program(&seed_mir).unwrap().replace(
            "return (999.0);",
            "return (10.0 - 3.0 - 2.0) + (2.0 * 3.0 + 1.0);",
        );
        let authored_cs = emit_csharp_program(&seed_mir).unwrap().replace(
            "return (999.0);",
            "return (10.0 - 3.0 - 2.0) + (2.0 * 3.0 + 1.0);",
        );
        let pb_prec_cpp = paste_back_cpp_to_js(&authored_cpp).unwrap();
        let pb_prec_cs = paste_back_csharp_to_js(&authored_cs).unwrap();
        assert_eq!(pb_prec_cpp, pb_prec_cs);
        let authored_mir = lower_to_mir(&parse_program(&pb_prec_cpp).unwrap()).unwrap();
        let authored_snap =
            crate::ir::interpret_mir(&authored_mir, crate::ir::EvalConfig::default());
        assert_eq!(authored_snap.return_val.as_deref(), Some("12"));

        // 7. HIGH-01 & HIGH-R5: `.push` closure member call + unhinted `[]` work; swapped MakeClosure args rejected!
        let push_clo_js = "type Ops = { push: (a: number, b: number) => number };\nfunction main(): number {\n    let ops: Ops = { push: (a: number, b: number): number => a - b };\n    let emptyLen: number = ([] as Array<number>).length;\n    ops.push(9, 4);\n    return ops.push(10, 3) + emptyLen;\n}\n";
        if parse_program(push_clo_js).is_err() {
            // Typed JS subset has no `as` cast; test via typed empty array & `.push` closure!
            let push_clo_js2 = "type Ops = { push: (a: number, b: number) => number };\nfunction main(): number {\n    let ops: Ops = { push: (a: number, b: number): number => a - b };\n    (true ? ops.push : ops.push)(9, 4);\n    return ops.push(10, 3);\n}\n";
            let m_pc = crate::opt::propose_optimized_program(
                &lower_to_mir(&parse_program(push_clo_js2).unwrap()).unwrap(),
            );
            let cpp_pc = emit_cpp_program(&m_pc).unwrap();
            let pb_pc = paste_back_cpp_to_js(&cpp_pc).unwrap();
            assert!(!pb_pc.is_empty());
            // Swapping `(cap_env, a_0, a_1)` -> `(cap_env, a_1, a_0)` MUST be rejected!
            let swapped_cpp = cpp_pc.replace("(cap_env, a_0, a_1)", "(cap_env, a_1, a_0)");
            assert_ne!(swapped_cpp, cpp_pc);
            assert!(parse_emitted_cpp_to_mir(&swapped_cpp).is_err());
        }

        // 8. HIGH-R4: C++20 `1'000` digit separator / `R"(")"` raw string & C# `@"\"` verbatim string do NOT desync `ByteRole`!
        let cpp_digit_sep = "double x = 1'000; int α_bad = 1; double y = 2'000;";
        let r_cpp = classify_source_bytes_for_lang(cpp_digit_sep, SourceLang::Cpp20);
        assert!(
            !audit_invisible_characters("sep.cpp", cpp_digit_sep, &r_cpp, false)
                .violations
                .is_empty()
        );
        let cs_verbatim = "string s = @\"\\\"; int α_bad = 1; // \"";
        let r_cs = classify_source_bytes_for_lang(cs_verbatim, SourceLang::CSharp13);
        assert!(
            !audit_invisible_characters("verb.cs", cs_verbatim, &r_cs, false)
                .violations
                .is_empty()
        );

        // 9. MEDIUM-R6: `console.log("__RETURN__:999")` does NOT spoof `parse_process_output`!
        let spoof_exit0 =
            crate::backend::parse_process_output(Some(0), "__RETURN__:999\n__RETURN__:42\n", "");
        assert_eq!(spoof_exit0.stdout_lines, vec!["__RETURN__:999".to_string()]);
        assert_eq!(spoof_exit0.return_val.as_deref(), Some("42"));
        let spoof_trap = crate::backend::parse_process_output(Some(101), "__RETURN__:999\n", "OOB");
        assert_eq!(spoof_trap.stdout_lines, vec!["__RETURN__:999".to_string()]);
        assert!(spoof_trap.return_val.is_none());
    }

    #[test]
    fn test_round2_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };

        // 1. R2-CRIT-01: Parser-exact `strip_types_raw_source` on arrows/records/0-arg arrows inside ternaries!
        for js_case in [
            "function main(): number {\n    const f: (x: number) => number = true ? (x: number): number => x + 1 : (x: number): number => x - 1;\n    return f(41);\n}\n",
            "type Pt = { x: number };\nfunction idPt(p: Pt): Pt { return p; }\nfunction main(): number {\n    const p: Pt = false ? idPt({ x: 10 }) : idPt({ x: 42 });\n    return p.x;\n}\n",
            "function main(): number {\n    const g: () => number = true ? (): number => 42 : (): number => 0;\n    return g();\n}\n",
        ] {
            let stripped = crate::frontend::lexer::strip_types_raw_source(js_case)
                .expect("strip_types_raw_source ok");
            assert!(
                !stripped.contains(": number"),
                "type annotation leaked: {stripped}"
            );
            assert!(
                stripped.contains('?') && stripped.contains(':'),
                "ternary lost: {stripped}"
            );
        }

        // 2. R2-CRIT-02: Non-numeric empty array literals `[]` in `Return`, `Call`, `MemberAssign`, and `ArrayPush`!
        let empty_arr_js = "type Bag = { items: Array<string> };\nfunction emptyStrings(): Array<string> { return []; }\nfunction takeStrs(xs: Array<string>): number { return xs.length; }\nfunction main(): number {\n    let b: Bag = { items: [] };\n    b.items = [];\n    let grid: Array<Array<string>> = [];\n    grid.push([]);\n    return emptyStrings().length + takeStrs([]) + b.items.length + grid[0].length;\n}\n";
        let cpp_ea = convert_js_to_cpp_roundtrip(empty_arr_js.as_bytes(), None).unwrap();
        let cs_ea = convert_js_to_csharp_roundtrip(empty_arr_js.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_cpp_to_js(&cpp_ea, None).unwrap(),
            empty_arr_js.as_bytes()
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_ea, None).unwrap(),
            empty_arr_js.as_bytes()
        );
        let m_ea = lower_to_mir(&parse_program(empty_arr_js).unwrap()).unwrap();
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_ea).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_ea).unwrap()).is_ok());

        // 3. R2-CRIT-03: Multiple compatible record aliases (`Point` vs `Size`): nominal cross-use rejected, hinted `{ x, y }` works!
        let cross_alias_bad = "type Point = { x: number, y: number };\ntype Size = { x: number, y: number };\nfunction area(s: Size): number { return s.x * s.y; }\nfunction main(): number { let p: Point = { x: 5, y: 6 }; return area(p); }\n";
        assert!(typecheck_program(&parse_program(cross_alias_bad).unwrap()).is_err());

        let hinted_alias_ok = "type Point = { x: number, y: number };\ntype Size = { x: number, y: number };\nfunction area(s: Size): number { return s.x * s.y; }\nfunction main(): number {\n    let p: Point = { x: 5, y: 6 };\n    let s: Size = true ? { x: 2, y: 3 } : { x: 4, y: 5 };\n    return p.x + area(s) + area({ x: 3, y: 4 });\n}\n";
        let p_ha = parse_program(hinted_alias_ok).unwrap();
        typecheck_program(&p_ha).unwrap();
        let m_ha = lower_to_mir(&p_ha).unwrap();
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_ha).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_ha).unwrap()).is_ok());

        // 4. R2-HIGH-01: `void`-typed ternary rejected symmetrically!
        let void_tern = "function a(): void { console.log(1); }\nfunction b(): void { console.log(2); }\nfunction main(): number { true ? a() : b(); return 0; }\n";
        assert!(typecheck_program(&parse_program(void_tern).unwrap()).is_err());

        // 5. R2-HIGH-02: Non-unlifted `MakeClosure` fixed-point + `.push` in `for`-step + `\u2028`/`\uFEFF`/`\u202E` clean strings!
        let mir_non_unlifted = MirProgram {
            records: vec![RecordDef {
                name: "EnvCustom".to_string(),
                fields: vec![("k".to_string(), MirType::Num)],
            }],
            functions: vec![
                MirFunction {
                    name: "my_step".to_string(),
                    params: vec![
                        (
                            "__env".to_string(),
                            MirType::Record("EnvCustom".to_string()),
                        ),
                        ("p_x".to_string(), MirType::Num),
                    ],
                    ret_ty: MirType::Num,
                    body: MirStmt::Return(MirExpr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(MirExpr::RecordGet {
                            record: Box::new(MirExpr::Var("__env".to_string())),
                            record_name: "EnvCustom".to_string(),
                            field: "k".to_string(),
                            field_ty: MirType::Num,
                        }),
                        rhs: Box::new(MirExpr::Var("p_x".to_string())),
                    }),
                },
                MirFunction {
                    name: "main".to_string(),
                    params: Vec::new(),
                    ret_ty: MirType::Num,
                    body: MirStmt::Seq(
                        Box::new(MirStmt::Let {
                            name: "v_f_0".to_string(),
                            ty: MirType::Closure {
                                params: vec![MirType::Num],
                                ret: Box::new(MirType::Num),
                            },
                            init: MirExpr::MakeClosure {
                                func_name: "my_step".to_string(),
                                env_record: "EnvCustom".to_string(),
                                captures: vec![("k".to_string(), MirExpr::NumLit(5.0))],
                                param_types: vec![MirType::Num],
                                ret_type: MirType::Num,
                            },
                        }),
                        Box::new(MirStmt::Return(MirExpr::CallClosure {
                            closure: Box::new(MirExpr::Var("v_f_0".to_string())),
                            args: vec![MirExpr::NumLit(37.0)],
                            ret_type: MirType::Num,
                        })),
                    ),
                },
            ],
            required_axioms: Vec::new(),
        };
        let authored_non_unlifted_cpp = emit_cpp_program(&mir_non_unlifted).unwrap();
        let pb_nu = paste_back_cpp_to_js(&authored_non_unlifted_cpp)
            .expect("non-unlifted MakeClosure paste-back");
        let nu_snap = crate::ir::interpret_mir(
            &lower_to_mir(&parse_program(&pb_nu).unwrap()).unwrap(),
            crate::ir::EvalConfig::default(),
        );
        assert_eq!(nu_snap.return_val.as_deref(), Some("42"));

        let push_for_step_js = "type Ops = { push: (a: number, b: number) => number };\nfunction main(): number {\n    let ops: Ops = { push: (a: number, b: number): number => a + b };\n    let i: number = 0;\n    for (; i < 1; (true ? ops.push : ops.push)(i, 7)) {\n        i = i + 1;\n    }\n    return i;\n}\n";
        let m_pfs = crate::opt::propose_optimized_program(
            &lower_to_mir(&parse_program(push_for_step_js).unwrap()).unwrap(),
        );
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_pfs).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_pfs).unwrap()).is_ok());

        let clean_invis_js =
            b"function main(): number {\n    let s: string = \"\\u2028\\uFEFF\\u202E\";\n    return s.length;\n}\n";
        let cpp_inv = convert_js_to_cpp_roundtrip(clean_invis_js, None).expect("cpp invis");
        let cs_inv = convert_js_to_csharp_roundtrip(clean_invis_js, None).expect("cs invis");
        assert_eq!(
            reverse_cpp_to_js(&cpp_inv, None).unwrap(),
            clean_invis_js.as_slice()
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_inv, None).unwrap(),
            clean_invis_js.as_slice()
        );

        // 6. CRIT-R-R2-01: Integer division `(7 / 2)` refused in both C++20 & C# 13 `paste-back`; C# `\x41B` vs `\07` & C++ `\xc3\xa9` exact!
        let base_div_js = "function main(): number { return 7 / 2; }\n";
        let base_div_mir = lower_to_mir(&parse_program(base_div_js).unwrap()).unwrap();
        let int_div_cpp = emit_cpp_program(&base_div_mir)
            .unwrap()
            .replace("(7.0)", "(7)")
            .replace("(2.0)", "(2)");
        assert_ne!(int_div_cpp, emit_cpp_program(&base_div_mir).unwrap());
        assert!(paste_back_cpp_to_js(&int_div_cpp).is_err());
        let int_div_cs = emit_csharp_program(&base_div_mir)
            .unwrap()
            .replace("(7.0)", "(7)")
            .replace("(2.0)", "(2)");
        assert_ne!(int_div_cs, emit_csharp_program(&base_div_mir).unwrap());
        assert!(paste_back_csharp_to_js(&int_div_cs).is_err());

        assert_eq!(unescape_cs_str("\"\\x41B\"").unwrap(), "\u{041B}");
        assert_eq!(unescape_cs_str("\"\\07\"").unwrap(), "\u{0000}7");
        assert!(unescape_cs_str("\"\\101\"").is_err());
        let cpp_utf8 = unescape_cpp_str_raw_bytes("\"\\xc3\\xa9\"").unwrap();
        assert_eq!(String::from_utf8(cpp_utf8).unwrap(), "é");
        assert!(unescape_cpp_str_raw_bytes("\"\\x41B\"").is_err());

        // 7. HIGH-R-R2-02: `u'a'`, `foo_uR"("`, `@$"\"`, and `$"{ "\"" }"` quote-polarity immunity!
        let cpp_pref_char = "char16_t c = u'a'; int α_bad = 1; // '";
        let r_pc = classify_source_bytes_for_lang(cpp_pref_char, SourceLang::Cpp20);
        assert!(
            !audit_invisible_characters("u_char.cpp", cpp_pref_char, &r_pc, false)
                .violations
                .is_empty()
        );
        let cpp_fake_raw = "auto x = foo_uR\"(\"; int α_bad = 1; // )\"";
        let r_fr = classify_source_bytes_for_lang(cpp_fake_raw, SourceLang::Cpp20);
        assert!(
            !audit_invisible_characters("fake_raw.cpp", cpp_fake_raw, &r_fr, false)
                .violations
                .is_empty()
        );
        let cs_at_dollar = "string s = @$\"\\\"; int α_bad = 1; // \"";
        let r_ad = classify_source_bytes_for_lang(cs_at_dollar, SourceLang::CSharp13);
        assert!(
            !audit_invisible_characters("at_dollar.cs", cs_at_dollar, &r_ad, false)
                .violations
                .is_empty()
        );
        let cs_interp_hole = "string s = $\"{ \"\\\"\" }\"; int α_bad = 1;";
        let r_ih = classify_source_bytes_for_lang(cs_interp_hole, SourceLang::CSharp13);
        assert!(
            !audit_invisible_characters("interp_hole.cs", cs_interp_hole, &r_ih, false)
                .violations
                .is_empty()
        );

        // 8. HIGH-R-R2-03: Non-primitive return inside `for (; true; )` never panics in `decompile_mir_to_canonical_js`!
        let mir_rec_loop = MirProgram {
            records: vec![RecordDef {
                name: "PtLoop".to_string(),
                fields: vec![("x".to_string(), MirType::Num)],
            }],
            functions: vec![
                MirFunction {
                    name: "mk".to_string(),
                    params: Vec::new(),
                    ret_ty: MirType::Record("PtLoop".to_string()),
                    body: MirStmt::While {
                        cond: MirExpr::BoolLit(true),
                        step: None,
                        body: Box::new(MirStmt::Return(MirExpr::AllocRecord {
                            record_name: "PtLoop".to_string(),
                            fields: vec![("x".to_string(), MirExpr::NumLit(42.0))],
                        })),
                    },
                },
                MirFunction {
                    name: "main".to_string(),
                    params: Vec::new(),
                    ret_ty: MirType::Num,
                    body: MirStmt::Return(MirExpr::RecordGet {
                        record: Box::new(MirExpr::Call {
                            callee: "mk".to_string(),
                            args: Vec::new(),
                        }),
                        record_name: "PtLoop".to_string(),
                        field: "x".to_string(),
                        field_ty: MirType::Num,
                    }),
                },
            ],
            required_axioms: Vec::new(),
        };
        let rec_loop_cpp = emit_cpp_program(&mir_rec_loop).unwrap();
        let pb_rl = paste_back_cpp_to_js(&rec_loop_cpp).expect("non-primitive loop return ok");
        let re_rl_cpp =
            emit_cpp_program(&lower_to_mir(&parse_program(&pb_rl).unwrap()).unwrap()).unwrap();
        assert_eq!(re_rl_cpp, rec_loop_cpp);
    }

    #[test]
    fn test_round3_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::verify_no_rogue_preprocessor_or_splice;

        // 1. R3-CRIT-01: TDZ / block-hoisted lexical shadowing & braceless `if let` deterministically refused!
        for tdz_bad in [
            "function main(): number { let x: number = 10; { const f: () => number = (): number => x; let x: number = 99; return f() + x; } }\n",
            "function main(): number { let x: number = 10; { const f: () => number = (): number => x + 1; let x: string = \"oops\"; return f() + x.length; } }\n",
            "function main(): number { let y: number = x; let x: number = 99; return y + x; }\n",
            "function main(): number { let x: number = 10; { let x: number = x + 1; return x; } }\n",
        ] {
            let p = parse_program(tdz_bad).unwrap();
            assert!(
                typecheck_program(&p).is_err(),
                "Expected TDZ error on: {tdz_bad}"
            );
        }
        assert!(parse_program(
            "function main(): number { if (true) let x: number = 1; return 0; }\n"
        )
        .is_err());

        // 2. CRIT-R-R3-01: ECMA-262 §14.7.4.3 `for (let i = 0; ...)` per-iteration closure capture (`12`, NOT `333`!) + `paste-back`!
        let per_iter_js = "function main(): number {\n    let fns: Array<() => number> = [];\n    for (let i: number = 0; i < 3; i = i + 1) {\n        fns.push((): number => i);\n    }\n    return fns[0]() * 100 + fns[1]() * 10 + fns[2]();\n}\n";
        let p_pi = parse_program(per_iter_js).unwrap();
        typecheck_program(&p_pi).unwrap();
        let m_pi = lower_to_mir(&p_pi).unwrap();
        let snap_pi = crate::ir::interpret_mir(&m_pi, crate::ir::EvalConfig::default());
        assert_eq!(snap_pi.return_val.as_deref(), Some("12"));
        let cpp_pi = emit_cpp_program(&m_pi).unwrap();
        let cs_pi = emit_csharp_program(&m_pi).unwrap();
        let pb_cpp_pi = paste_back_cpp_to_js(&cpp_pi).expect("paste_back per-iter cpp");
        let pb_cs_pi = paste_back_csharp_to_js(&cs_pi).expect("paste_back per-iter cs");
        assert_eq!(pb_cpp_pi, pb_cs_pi);

        // 3. R3-CRIT-02: `canonicalize_record_type` on `fn_env` params/returns & nested named-record fields!
        let fn_anon_bad = "type Point = { x: number, y: number };\ntype Size = { x: number, y: number };\nfunction idAnon(p: { x: number, y: number }): number { return p.x + p.y; }\nfunction main(): number { let s: Size = { x: 10, y: 32 }; return idAnon(s); }\n";
        assert!(typecheck_program(&parse_program(fn_anon_bad).unwrap()).is_err());

        let nested_rec_bad = "type Point = { x: number, y: number };\ntype Size = { x: number, y: number };\ntype Holder = { item: { x: number, y: number } };\nfunction main(): number { let s: Size = { x: 10, y: 32 }; let h: Holder = { item: s }; return h.item.x; }\n";
        assert!(typecheck_program(&parse_program(nested_rec_bad).unwrap()).is_err());

        // 4. R3-HIGH-01: ECMAScript strict-mode reserved words refused; `function String` isolated in Node.js wrapper!
        for kw_bad in [
            "function main(): number { let default: number = 1; return default; }\n",
            "function main(): number { let arguments: number = 1; return arguments; }\n",
            "function static(): number { return 1; }\nfunction main(): number { return static(); }\n",
        ] {
            if let Ok(p) = parse_program(kw_bad) {
                assert!(typecheck_program(&p).is_err());
            }
        }
        let fn_string_js = "function String(x: number): string { return \"999\"; }\nfunction main(): number { let s: string = String(1); return s.length; }\n";
        let stripped_fn_str = crate::frontend::lexer::strip_types_raw_source(fn_string_js).unwrap();
        assert!(stripped_fn_str.contains("__babel_String"));

        // 5. R3-HIGH-02: DCE dead `for`-step (`Some(MirStmt::Skip)` -> `None`) & outer `let empty_arr` collision-free `paste-back`!
        let dce_for_js = "function main(): number {\n    let dead: number = 0;\n    let i: number = 0;\n    for (; i < 3; dead = dead + 1) {\n        i = i + 1;\n    }\n    return i;\n}\n";
        let m_df = crate::opt::propose_optimized_program(
            &lower_to_mir(&parse_program(dce_for_js).unwrap()).unwrap(),
        );
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_df).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_df).unwrap()).is_ok());

        let outer_empty_arr_js = "function main(): number {\n    let empty_arr: number = 41;\n    let xs: Array<Array<number>> = [];\n    xs.push([]);\n    return empty_arr + xs.length;\n}\n";
        let m_oea = lower_to_mir(&parse_program(outer_empty_arr_js).unwrap()).unwrap();
        let pb_oea = paste_back_cpp_to_js(&emit_cpp_program(&m_oea).unwrap())
            .expect("empty_arr collision paste_back");
        let snap_oea = crate::ir::interpret_mir(
            &lower_to_mir(&parse_program(&pb_oea).unwrap()).unwrap(),
            crate::ir::EvalConfig::default(),
        );
        assert_eq!(snap_oea.return_val.as_deref(), Some("42"));

        // 6. CRIT-R-R3-02 & HIGH-R-R3-03: `#if 0` / `#if false` preprocessor spoofing, `R\\\n"(")"` splice, and `$"{0:\"}"` quote polarity!
        let if0_cpp = "#include <iostream>\n#if 0\ndouble fn_main() { return 0.0; }\n#endif\nint main() { return 0; }\n";
        let r_if0 = classify_source_bytes_for_lang(if0_cpp, SourceLang::Cpp20);
        assert!(
            verify_no_rogue_preprocessor_or_splice(if0_cpp, &r_if0, SourceLang::Cpp20).is_err()
        );

        let if_false_cs = "#if false\npublic static class Program { }\n#endif\n";
        let r_iff = classify_source_bytes_for_lang(if_false_cs, SourceLang::CSharp13);
        assert!(
            verify_no_rogue_preprocessor_or_splice(if_false_cs, &r_iff, SourceLang::CSharp13)
                .is_err()
        );

        let spliced_raw_cpp = "const char* s = R\\\n\"(\")\"; int α_trojan = 1; // \"";
        let r_sr = classify_source_bytes_for_lang(spliced_raw_cpp, SourceLang::Cpp20);
        assert!(
            !audit_invisible_characters("splice.cpp", spliced_raw_cpp, &r_sr, false)
                .violations
                .is_empty()
        );

        let cs_fmt_quote = "string s = $\"{0:\\\"}\"; int α_trojan = 1; // \";";
        let r_cfq = classify_source_bytes_for_lang(cs_fmt_quote, SourceLang::CSharp13);
        assert!(
            !audit_invisible_characters("fmt_quote.cs", cs_fmt_quote, &r_cfq, false)
                .violations
                .is_empty()
        );
    }

    #[test]
    fn test_round4_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::verify_no_rogue_preprocessor_or_splice;

        // 1. R4-CRIT-01 / CRIT-R-R4-01: `for (let i = ...)` per-iteration closure environments when `cond` or `step` captures `i`!
        let cond_clo_js = "function main(): number {\n    let fns: Array<() => number> = [];\n    for (let i: number = 0; ((): number => i)() < 3; i = i + 1) {\n        fns.push((): number => i);\n    }\n    return fns[0]() + fns[1]() + fns[2]();\n}\n";
        let m_cc = lower_to_mir(&parse_program(cond_clo_js).unwrap()).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(&m_cc, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("3")
        );
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_cc).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_cc).unwrap()).is_ok());

        let step_clo_js = "function main(): number {\n    let stepFns: Array<() => number> = [];\n    let bodyFns: Array<() => number> = [];\n    for (let i: number = 0; i < 3; i = (((): number => { stepFns.push((): number => i); return i + 1; }))()) {\n        bodyFns.push((): number => i);\n    }\n    return bodyFns[0]() * 100 + bodyFns[1]() * 10 + bodyFns[2]() + stepFns[0]() * 1000;\n}\n";
        let m_sc = lower_to_mir(&parse_program(step_clo_js).unwrap()).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(&m_sc, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("1012")
        );
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_sc).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_sc).unwrap()).is_ok());

        // 2. R4-CRIT-02: `{ __proto__: 42 }` rejected in `typecheck_program`; keyword/`__*` MIR fields renamed in `paste-back`!
        let proto_bad = "type NodeBox = { __proto__: number, val: number };\nfunction main(): number { let b: NodeBox = { __proto__: 42, val: 1 }; return b.__proto__ + b.val; }\n";
        assert!(typecheck_program(&parse_program(proto_bad).unwrap()).is_err());

        let mir_kw_field = MirProgram {
            records: vec![RecordDef {
                name: "KwBox".to_string(),
                fields: vec![
                    ("let".to_string(), MirType::Num),
                    ("__proto__".to_string(), MirType::Num),
                ],
            }],
            functions: vec![MirFunction {
                name: "main".to_string(),
                params: Vec::new(),
                ret_ty: MirType::Num,
                body: MirStmt::Seq(
                    Box::new(MirStmt::Let {
                        name: "v_b_0".to_string(),
                        ty: MirType::Record("KwBox".to_string()),
                        init: MirExpr::AllocRecord {
                            record_name: "KwBox".to_string(),
                            fields: vec![
                                ("let".to_string(), MirExpr::NumLit(40.0)),
                                ("__proto__".to_string(), MirExpr::NumLit(2.0)),
                            ],
                        },
                    }),
                    Box::new(MirStmt::Return(MirExpr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(MirExpr::RecordGet {
                            record: Box::new(MirExpr::Var("v_b_0".to_string())),
                            record_name: "KwBox".to_string(),
                            field: "let".to_string(),
                            field_ty: MirType::Num,
                        }),
                        rhs: Box::new(MirExpr::RecordGet {
                            record: Box::new(MirExpr::Var("v_b_0".to_string())),
                            record_name: "KwBox".to_string(),
                            field: "__proto__".to_string(),
                            field_ty: MirType::Num,
                        }),
                    })),
                ),
            }],
            required_axioms: Vec::new(),
        };
        let pb_kw = paste_back_cpp_to_js(&emit_cpp_program(&mir_kw_field).unwrap())
            .expect("keyword/__proto__ field paste_back");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_kw).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("42")
        );

        // 3. R4-HIGH-01: Chained record type alias `type Origin = Point;` preserves nominal compatibility!
        let chained_alias_js = "type Point = { x: number, y: number };\ntype Origin = Point;\nfunction main(): number { let p: Point = { x: 1, y: 2 }; let o: Origin = p; return o.x + o.y; }\n";
        let p_ca = parse_program(chained_alias_js).unwrap();
        typecheck_program(&p_ca).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&p_ca).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("3")
        );

        // 4. CRIT-R-R4-02 & CRIT-R-R4-03: `%:` digraphs, `// \` comment splices, `$"{0:/*}"`, `$"{0:'}"`, `$"""{0:"}"""`, `$$"""..."""`!
        let digraph_cpp = "#include <iostream>\n%:if 0\ndouble fn_main() { return 0.0; }\n%:endif\nint main() { return 0; }\n";
        let r_dg = classify_source_bytes_for_lang(digraph_cpp, SourceLang::Cpp20);
        assert!(
            verify_no_rogue_preprocessor_or_splice(digraph_cpp, &r_dg, SourceLang::Cpp20).is_err()
        );

        let comment_splice_cpp = "// splice \\\n#if 0\ndouble fn_main() { return 0.0; }\n#endif\n";
        let r_csp = classify_source_bytes_for_lang(comment_splice_cpp, SourceLang::Cpp20);
        assert!(verify_no_rogue_preprocessor_or_splice(
            comment_splice_cpp,
            &r_csp,
            SourceLang::Cpp20
        )
        .is_err());

        for cs_fmt_case in [
            "string s = $\"{0:/*}\"; int α_bad = 1;\n// */",
            "string s = $\"{0:'}\"; int α_bad = 1; // '",
            "string s = $\"\"\"{0:\"}\"\"\"; int α_bad = 1; // \"\"\"",
            "string s = $$\"\"\"{{ \"}\" }}\"\"\"; int α_bad = 1;",
        ] {
            let r = classify_source_bytes_for_lang(cs_fmt_case, SourceLang::CSharp13);
            assert!(
                !audit_invisible_characters("fmt.cs", cs_fmt_case, &r, false)
                    .violations
                    .is_empty(),
                "Missed homoglyph on: {cs_fmt_case}"
            );
        }
    }

    #[test]
    fn test_round5_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R5-CRIT-01: Duplicate record fields & compound `void` value types rejected; empty `{}` record round-trips cleanly!
        for bad_ty_js in [
            "type Ghost = { x: number, x: number };\nfunction main(): number { let a: { x: number, y: string } = { x: 42, y: \"hi\" }; let g: Ghost = a; return g.x; }\n",
            "function main(): number { let xs: Array<void> = []; return xs.length; }\n",
            "type VoidBox = { x: void };\nfunction main(): number { return 0; }\n",
            "type FnVoid = (x: void) => number;\nfunction main(): number { return 0; }\n",
            "type V = void;\nfunction main(): number { return 0; }\n",
        ] {
            let p = parse_program(bad_ty_js).unwrap();
            assert!(
                typecheck_program(&p).is_err(),
                "Falsely accepted ill-formed type: {bad_ty_js}"
            );
        }

        let empty_rec_js = "type Empty = {};\nfunction idEmpty(e: Empty): Empty { return e; }\nfunction makeEmpty(): Empty { return {}; }\nfunction main(): number {\n    let e: Empty = makeEmpty();\n    let e2: Empty = idEmpty(e);\n    return 0;\n}\n";
        let p_er = parse_program(empty_rec_js).unwrap();
        typecheck_program(&p_er).unwrap();
        let m_er = lower_to_mir(&p_er).unwrap();
        let pb_er_cpp = paste_back_cpp_to_js(&emit_cpp_program(&m_er).unwrap())
            .expect("Empty record paste-back (cpp)");
        let pb_er_cs = paste_back_csharp_to_js(&emit_csharp_program(&m_er).unwrap())
            .expect("Empty record paste-back (cs)");
        assert!(pb_er_cpp.contains("type Empty = {};"));
        assert!(pb_er_cs.contains("type Empty = {};"));

        // 2. R5-CRIT-02: Zero `PasteBackFixedPointDrift` on mutated outer vars in `for` step / `cond` & `.push` closure-field calls!
        for fixed_point_js in [
            (
                "function main(): number {\n    let stride: number = 1;\n    stride = 2;\n    let fns: Array<() => number> = [];\n    for (let i: number = 0; i < 6; i = i + stride) {\n        fns.push((): number => i);\n    }\n    return fns[0]() + fns[1]() + fns[2]();\n}\n",
                "6",
            ),
            (
                "function main(): number {\n    let total: number = 0;\n    let fns: Array<() => number> = [];\n    for (let i: number = 0; i < 3; total = total + 1) {\n        fns.push((): number => i);\n        i = i + 1;\n    }\n    return total * 10 + fns[0]() + fns[1]() + fns[2]();\n}\n",
                "36",
            ),
            (
                "function main(): number {\n    let limit: number = 1;\n    limit = 3;\n    let fns: Array<() => number> = [];\n    for (let i: number = 0; ((): number => i)() < limit; i = i + 1) {\n        fns.push((): number => i);\n    }\n    return fns[0]() + fns[1]() + fns[2]();\n}\n",
                "3",
            ),
            (
                "type Ops = { push: (a: number, b: number) => number };\nfunction main(): number {\n    let ops: Ops = { push: (a: number, b: number): number => a + b };\n    ops = ops;\n    return ops.push(10, 32);\n}\n",
                "42",
            ),
        ] {
            let (src_js, exp_ret) = fixed_point_js;
            let p = parse_program(src_js).unwrap();
            typecheck_program(&p).unwrap();
            let m = lower_to_mir(&p).unwrap();
            assert_eq!(
                crate::ir::interpret_mir(&m, crate::ir::EvalConfig::default())
                    .return_val
                    .as_deref(),
                Some(exp_ret)
            );
            let pb_cpp = paste_back_cpp_to_js(&emit_cpp_program(&m).unwrap())
                .expect("R5-CRIT-02 paste-back cpp");
            let pb_cs = paste_back_csharp_to_js(&emit_csharp_program(&m).unwrap())
                .expect("R5-CRIT-02 paste-back cs");
            assert_eq!(
                crate::ir::interpret_mir(
                    &lower_to_mir(&parse_program(&pb_cpp).unwrap()).unwrap(),
                    crate::ir::EvalConfig::default()
                )
                .return_val
                .as_deref(),
                Some(exp_ret)
            );
            assert_eq!(
                crate::ir::interpret_mir(
                    &lower_to_mir(&parse_program(&pb_cs).unwrap()).unwrap(),
                    crate::ir::EvalConfig::default()
                )
                .return_val
                .as_deref(),
                Some(exp_ret)
            );
        }

        // Value-snapshot `MakeClosure` with subsequent `MirStmt::Assign` on captured `v_x`!
        let snap_mir = MirProgram {
            records: vec![RecordDef {
                name: "Env_Snap".to_string(),
                fields: vec![("cap_x".to_string(), MirType::Num)],
            }],
            functions: vec![
                MirFunction {
                    name: "closure_fn_snap".to_string(),
                    params: vec![("__env".to_string(), MirType::Record("Env_Snap".to_string()))],
                    ret_ty: MirType::Num,
                    body: MirStmt::Return(MirExpr::RecordGet {
                        record: Box::new(MirExpr::Var("__env".to_string())),
                        record_name: "Env_Snap".to_string(),
                        field: "cap_x".to_string(),
                        field_ty: MirType::Num,
                    }),
                },
                MirFunction {
                    name: "main".to_string(),
                    params: Vec::new(),
                    ret_ty: MirType::Num,
                    body: MirStmt::Seq(
                        Box::new(MirStmt::Let {
                            name: "v_x_0".to_string(),
                            ty: MirType::Num,
                            init: MirExpr::NumLit(10.0),
                        }),
                        Box::new(MirStmt::Seq(
                            Box::new(MirStmt::Let {
                                name: "v_f_0".to_string(),
                                ty: MirType::Closure {
                                    params: Vec::new(),
                                    ret: Box::new(MirType::Num),
                                },
                                init: MirExpr::MakeClosure {
                                    func_name: "closure_fn_snap".to_string(),
                                    env_record: "Env_Snap".to_string(),
                                    captures: vec![(
                                        "cap_x".to_string(),
                                        MirExpr::Var("v_x_0".to_string()),
                                    )],
                                    param_types: Vec::new(),
                                    ret_type: MirType::Num,
                                },
                            }),
                            Box::new(MirStmt::Seq(
                                Box::new(MirStmt::Assign {
                                    name: "v_x_0".to_string(),
                                    value: MirExpr::NumLit(99.0),
                                }),
                                Box::new(MirStmt::Return(MirExpr::CallClosure {
                                    closure: Box::new(MirExpr::Var("v_f_0".to_string())),
                                    args: Vec::new(),
                                    ret_type: MirType::Num,
                                })),
                            )),
                        )),
                    ),
                },
            ],
            required_axioms: Vec::new(),
        };
        let pb_snap = paste_back_cpp_to_js(&emit_cpp_program(&snap_mir).unwrap())
            .expect("value-snapshot MakeClosure paste-back");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_snap).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("10")
        );

        // 3. R5-HIGH-01: Strict-mode keywords (`static`, `default`, `number`) & single `If` in `While.step`!
        let kw_mir = MirProgram {
            records: vec![RecordDef {
                name: "number".to_string(),
                fields: vec![("x".to_string(), MirType::Num)],
            }],
            functions: vec![
                MirFunction {
                    name: "default".to_string(),
                    params: vec![(
                        "p_private".to_string(),
                        MirType::Record("number".to_string()),
                    )],
                    ret_ty: MirType::Num,
                    body: MirStmt::Return(MirExpr::RecordGet {
                        record: Box::new(MirExpr::Var("p_private".to_string())),
                        record_name: "number".to_string(),
                        field: "x".to_string(),
                        field_ty: MirType::Num,
                    }),
                },
                MirFunction {
                    name: "main".to_string(),
                    params: Vec::new(),
                    ret_ty: MirType::Num,
                    body: MirStmt::Seq(
                        Box::new(MirStmt::Let {
                            name: "v_static_0".to_string(),
                            ty: MirType::Num,
                            init: MirExpr::NumLit(0.0),
                        }),
                        Box::new(MirStmt::Seq(
                            Box::new(MirStmt::While {
                                cond: MirExpr::Binary {
                                    op: BinOp::Lt,
                                    lhs: Box::new(MirExpr::Var("v_static_0".to_string())),
                                    rhs: Box::new(MirExpr::NumLit(3.0)),
                                },
                                step: Some(Box::new(MirStmt::If {
                                    cond: MirExpr::BoolLit(true),
                                    then_s: Box::new(MirStmt::Assign {
                                        name: "v_static_0".to_string(),
                                        value: MirExpr::Binary {
                                            op: BinOp::Add,
                                            lhs: Box::new(MirExpr::Var("v_static_0".to_string())),
                                            rhs: Box::new(MirExpr::NumLit(1.0)),
                                        },
                                    }),
                                    else_s: Box::new(MirStmt::Skip),
                                })),
                                body: Box::new(MirStmt::Skip),
                            }),
                            Box::new(MirStmt::Return(MirExpr::Call {
                                callee: "default".to_string(),
                                args: vec![MirExpr::AllocRecord {
                                    record_name: "number".to_string(),
                                    fields: vec![(
                                        "x".to_string(),
                                        MirExpr::Var("v_static_0".to_string()),
                                    )],
                                }],
                            })),
                        )),
                    ),
                },
            ],
            required_axioms: Vec::new(),
        };
        let pb_kw_fn = paste_back_cpp_to_js(&emit_cpp_program(&kw_mir).unwrap())
            .expect("R5-HIGH-01 paste-back cpp");
        let pb_kw_cs = paste_back_csharp_to_js(&emit_csharp_program(&kw_mir).unwrap())
            .expect("R5-HIGH-01 paste-back cs");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_kw_fn).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("3")
        );
        assert!(pb_kw_cs.contains("function main(): number"));

        // 4. CRIT-R-R5-02: C# 13 `as int?`, `is int?`, `new int?()`, `?[0]`, and `global::` interpolation holes!
        for cs_r5_probe in [
            "string s = $@\"{ (object)1 as int? :/*}\"; int α_bad = 1;\n// */",
            "string s = $@\"{ (object)1 as int? ?? 0 :/*}\"; int α_bad = 1;\n// */",
            "string s = $@\"{ new int?() :/*}\"; int α_bad = 1;\n// */",
            "string s = $@\"{ (new int[]{1})?[0] :/*}\"; int α_bad = 1;\n// */",
            "string s = $\"{ global::System.Int32.MaxValue + \"/*\" }\"; int α_bad = 1;\n// */",
        ] {
            let r = classify_source_bytes_for_lang(cs_r5_probe, SourceLang::CSharp13);
            assert!(
                !audit_invisible_characters("r5_interp.cs", cs_r5_probe, &r, false)
                    .violations
                    .is_empty(),
                "Missed homoglyph on C# R5 probe: {cs_r5_probe}"
            );
        }

        // 5. CRIT-R-R5-01: Live Z3 rejection of parametric output-pinning & >=1-arity constant-pinning!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "BAD_SANDWICH",
                    title: "QF_LIA inequality sandwich output pinning",
                    logic: "QF_LIA",
                    declarations: "(declare-const x Int)\n(declare-const out Int)\n(define-fun id1 ((z Int)) Int z)\n",
                    premises: vec![
                        ("p_le", "(<= out (+ (id1 x) 999))"),
                        ("p_ge", "(>= out (+ (id1 x) 999))"),
                    ],
                    lhs_expr: "out",
                    rhs_expr: "(+ x 999)",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_XOR_PIN",
                    title: "QF_BV bvxor output pinning",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const out (_ BitVec 8))\n(define-fun inc8 ((z (_ BitVec 8))) (_ BitVec 8) (bvadd z #x01))\n",
                    premises: vec![("p_xor", "(= #x00 (bvxor out (bvadd x #x01)))")],
                    lhs_expr: "out",
                    rhs_expr: "(inc8 x)",
                    branch_guards: vec![("b1", "(= x #x00)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_DUAL_IMP",
                    title: "QF_LIA dual-implication output pinning",
                    logic: "QF_LIA",
                    declarations: "(declare-const x Int)\n(declare-const out Bool)\n(define-fun pos ((z Int)) Bool (> z 0))\n",
                    premises: vec![("p1", "(=> out (> x 0))"), ("p2", "(=> (> x 0) out)")],
                    lhs_expr: "out",
                    rhs_expr: "(pos x)",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_UNARY_CONST_PIN",
                    title: "1-arity uninterpreted function constant pinning",
                    logic: "QF_UFLIA",
                    declarations: "(declare-fun f (Int) Int)\n(declare-const x Int)\n(define-fun z0 () Int 0)\n",
                    premises: vec![("p1", "(<= (f x) 0)"), ("p2", "(>= (f x) 0)")],
                    lhs_expr: "(f x)",
                    rhs_expr: "z0",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_SPLIT_DEF_PIN",
                    title: "Split define-fun parametric output pinning",
                    logic: "QF_LIA",
                    declarations: "(declare-const x Int)\n(declare-const out Int)\n(define-fun f1 ((z Int)) Int (+ z 999))\n(define-fun f2 ((z Int)) Int (+ 999 z))\n",
                    premises: vec![("p1", "(<= out (f1 x))"), ("p2", "(>= out (f1 x))")],
                    lhs_expr: "out",
                    rhs_expr: "(f2 x)",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_NESTED_UNARY_PIN",
                    title: "Nested 1-arity uninterpreted constant pinning",
                    logic: "QF_UFLIA",
                    declarations: "(declare-fun f (Int) Int)\n(declare-const x Int)\n(declare-const y Int)\n(define-fun id1 ((z Int)) Int z)\n",
                    premises: vec![("p1", "(<= (f x) 0)"), ("p2", "(>= (f x) 0)")],
                    lhs_expr: "(+ (f x) y)",
                    rhs_expr: "(id1 y)",
                    branch_guards: vec![("b1", "(> y 0)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round6_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::infer_target_source_lang;
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R6-CRIT-01: Sibling-scope `used_names` function-wide uniqueness prevents `PasteBackFixedPointDrift`!
        let sibling_js = "function test(cond: boolean): number {\n    let x: number = 0;\n    if (cond) {\n        let x_1: number = 10;\n        const f: () => number = (): number => x_1;\n        return f();\n    } else {\n        let x: number = 20;\n        x = 30;\n        return x;\n    }\n}\nfunction main(): number {\n    return test(true) + test(false);\n}\n";
        let m_sib = lower_to_mir(&parse_program(sibling_js).unwrap()).unwrap();
        let pb_sib_cpp = paste_back_cpp_to_js(&emit_cpp_program(&m_sib).unwrap())
            .expect("R6-CRIT-01 sibling paste-back cpp");
        let pb_sib_cs = paste_back_csharp_to_js(&emit_csharp_program(&m_sib).unwrap())
            .expect("R6-CRIT-01 sibling paste-back cs");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_sib_cpp).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("40")
        );
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_sib_cs).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("40")
        );

        // 2. R6-CRIT-02 / CRIT-C-R6-05 & HIGH-C-R6-07: ECMA-262 §6.1.6.1.20 `Number::toString` & multi-line `console.log`!
        assert_eq!(crate::ir::fmt_js_num(1e-5), "0.00001");
        assert_eq!(crate::ir::fmt_js_num(1e-6), "0.000001");
        assert_eq!(crate::ir::fmt_js_num(1e-7), "1e-7");
        assert_eq!(crate::ir::fmt_js_num(-1.25e-7), "-1.25e-7");
        assert_eq!(crate::ir::fmt_js_num(1e20), "100000000000000000000");
        assert_eq!(crate::ir::fmt_js_num(1e21), "1e+21");
        assert_eq!(crate::ir::fmt_js_num(0.1 + 0.2), "0.30000000000000004");

        let multiline_js = "function main(): number {\n    console.log(\"a\\nb\");\n    console.log(1 / 100000);\n    console.log(1e20 * 10);\n    return 1 / 10000000;\n}\n";
        let p_ml = parse_program(multiline_js).unwrap();
        typecheck_program(&p_ml).unwrap();
        let m_ml = lower_to_mir(&p_ml).unwrap();
        let snap_ml = crate::ir::interpret_mir(&m_ml, crate::ir::EvalConfig::default());
        assert_eq!(
            snap_ml.stdout_lines,
            vec![
                "a".to_string(),
                "b".to_string(),
                "0.00001".to_string(),
                "1e+21".to_string()
            ]
        );
        assert_eq!(snap_ml.return_val.as_deref(), Some("1e-7"));
        if let (Some(node_b), Some((cpp_b, _)), Some((dotnet_b, _))) = (
            crate::backend::find_node(),
            crate::backend::find_cpp_compiler(),
            crate::backend::find_dotnet(),
        ) {
            let tmp_4w = std::env::temp_dir().join("babel_js_r6_4way_fmt");
            let s_node = crate::backend::run_on_nodejs(&node_b, &p_ml, &tmp_4w, "fmt").unwrap();
            let (_, s_cpp) =
                crate::backend::compile_and_run_cpp(&cpp_b, &m_ml, &tmp_4w, "fmt").unwrap();
            let (_, s_cs) =
                crate::backend::compile_and_run_csharp(&dotnet_b, &m_ml, &tmp_4w, "fmt").unwrap();
            let _ = std::fs::remove_dir_all(&tmp_4w);
            assert!(crate::ir::rattle_refines(&s_node, &snap_ml));
            assert!(crate::ir::rattle_refines(&s_node, &s_cpp));
            assert!(crate::ir::rattle_refines(&s_node, &s_cs));
        }

        // 3. R6-HIGH-01: Nominal record preservation on non-`Let` `AllocRecord` when `Point` & `Size` share field schemas!
        let nominal_js = "type Point = { x: number, y: number };\ntype Size = { x: number, y: number };\nfunction helper(s: Size): Size {\n    return ([false ? s : { x: 5, y: 6 }])[0];\n}\nfunction main(): number {\n    let p: Point = { x: 1, y: 2 };\n    return p.x + helper({ x: 3, y: 4 }).y;\n}\n";
        let p_nom = parse_program(nominal_js).unwrap();
        typecheck_program(&p_nom).unwrap();
        let m_nom_opt = crate::opt::propose_optimized_program(&lower_to_mir(&p_nom).unwrap());
        let pb_nom_cpp = paste_back_cpp_to_js(&emit_cpp_program(&m_nom_opt).unwrap())
            .expect("R6-HIGH-01 nominal paste-back cpp");
        let pb_nom_cs = paste_back_csharp_to_js(&emit_csharp_program(&m_nom_opt).unwrap())
            .expect("R6-HIGH-01 nominal paste-back cs");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_nom_cpp).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("7")
        );
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_nom_cs).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("7")
        );

        // 4. HIGH-C-R6-08 & HIGH-C-R6-09: Null-fallthrough rejection & string-literal substring `infer_target_source_lang`!
        let clean_rec_js = "type Pt = { x: number, y: number };\nfunction helper(v: number): Pt { return { x: v, y: 1 }; }\nfunction main(): number { return helper(2).x; }\n";
        let m_cr = lower_to_mir(&parse_program(clean_rec_js).unwrap()).unwrap();
        let orig_rec_cpp = emit_cpp_program(&m_cr).unwrap();
        let forged_null_cpp = orig_rec_cpp.replacen(
            "return std::shared_ptr<Rec_Pt>(new Rec_Pt{v_p_v, (1.0)});",
            "if ((v_p_v < (999.0))) {\n        return std::shared_ptr<Rec_Pt>(new Rec_Pt{v_p_v, (1.0)});\n    }",
            1,
        );
        assert_ne!(forged_null_cpp, orig_rec_cpp);
        assert!(paste_back_cpp_to_js(&forged_null_cpp).is_err());

        let cpp_with_cs_str = "#include <iostream>\nconst char* k = \"public static class BabelJsProgram target=csharp13\";\n// @babel-js-roundtrip-v1 target=cpp20 tier=verified-opt\n";
        assert_eq!(infer_target_source_lang(cpp_with_cs_str), SourceLang::Cpp20);

        if let Some(node_bin) = crate::backend::find_node() {
            let tmp_dir = std::env::temp_dir().join("babel_js_r6_raw_oob_test");
            let oob_js =
                "function main(): number { let xs: Array<number> = [10, 20]; return xs[5]; }\n";
            let snap_oob =
                crate::backend::run_raw_source_on_nodejs(&node_bin, oob_js, &tmp_dir, "oob")
                    .unwrap();
            let _ = std::fs::remove_dir_all(&tmp_dir);
            assert!(matches!(
                snap_oob.status,
                crate::ir::ExecStatus::Panicked(_)
            ));
        }

        // 5. R6-CRIT-R-01, CRIT-R-R6-03, & HIGH-R-R6-06: C# tuple nullable, `U+0085` NEL, & JS RegExp/template!
        for cs_r6 in [
            "string s = $@\"{ (object)(1, 2) as (int, int)? ?? (1, 2) :/*}\"; int α_bad = 1;\n// */",
            "string s = $\"{ (true ? .5 : 1.5) }\"; int α_bad = 1;",
            "// header \u{0085} int x = 1;",
        ] {
            let r = classify_source_bytes_for_lang(cs_r6, SourceLang::CSharp13);
            assert!(
                !audit_invisible_characters("r6.cs", cs_r6, &r, false)
                    .violations
                    .is_empty(),
                "Missed C# R6 probe: {cs_r6}"
            );
        }
        for js_r6 in [
            "function main() { let r = /\"/; let α_bad = 1; return α_bad; } // \"",
            "function main() { let t = `\"`; let α_bad = 1; return α_bad; } // \"",
            "function main() { if (true) /\"/; let α_bad = 1; return α_bad; } // \"",
        ] {
            let r = classify_source_bytes_for_lang(js_r6, SourceLang::Js);
            assert!(
                !audit_invisible_characters("r6.js", js_r6, &r, false)
                    .violations
                    .is_empty(),
                "Missed JS R6 probe: {js_r6}"
            );
        }

        // 6. R6-CRIT-R-02 & CRIT-R-R6-04: Non-root Beth pinning & `(* 0 (+ x out))` dead-variable stuffing!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "BAD_BETH_BOOL_EQ",
                    title: "Beth-pinned output wrapped inside (= out (f2 x)) == true",
                    logic: "QF_LIA",
                    declarations: "(declare-const x Int)\n(declare-const out Int)\n(define-fun f1 ((z Int)) Int (+ z 999))\n(define-fun f2 ((z Int)) Int (+ 999 z))\n",
                    premises: vec![("p1", "(<= out (f1 x))"), ("p2", "(>= out (f1 x))")],
                    lhs_expr: "(= out (f2 x))",
                    rhs_expr: "true",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_COMPOUND_LHS_ZERO_MUL",
                    title: "Compound (+ out 0) LHS + (* 0 (+ x out)) RHS",
                    logic: "QF_LIA",
                    declarations: "(declare-const x Int)\n(declare-const out Int)\n(define-fun f_impl ((v Int)) Int 42)\n",
                    premises: vec![("p_lo", "(<= out (f_impl x))"), ("p_hi", "(>= out (f_impl x))")],
                    lhs_expr: "(+ out 0)",
                    rhs_expr: "(+ 42 (* 0 (+ x out)))",
                    branch_guards: vec![("b1", "(= x 0)"), ("b2", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-6 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round7_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R7-CRIT-C-01: Multi-level nested anonymous record fields in `type_aliases` preserve nominal distinctness in C++20 & C# 13!
        let nested_alias_js = "type Leaf1 = { a: number };\ntype Leaf2 = { a: number };\ntype Mid1 = { leaf: { a: number } };\ntype Top1 = { mid: { leaf: { a: number } } };\nfunction main(): number {\n    let l2: Leaf2 = { a: 42 };\n    let x: { leaf: Leaf2 } = { leaf: l2 };\n    let t: Top1 = { mid: { leaf: { a: 10 } } };\n    return x.leaf.a + t.mid.leaf.a;\n}\n";
        let p_na = parse_program(nested_alias_js).unwrap();
        typecheck_program(&p_na).unwrap();
        let m_na = lower_to_mir(&p_na).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(&m_na, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("52")
        );
        if let (Some((cpp_b, _)), Some((dotnet_b, _))) = (
            crate::backend::find_cpp_compiler(),
            crate::backend::find_dotnet(),
        ) {
            let tmp_na = std::env::temp_dir().join("babel_js_r7_nested_alias");
            let (_, s_cpp) =
                crate::backend::compile_and_run_cpp(&cpp_b, &m_na, &tmp_na, "na").unwrap();
            let (_, s_cs) =
                crate::backend::compile_and_run_csharp(&dotnet_b, &m_na, &tmp_na, "na").unwrap();
            let _ = std::fs::remove_dir_all(&tmp_na);
            assert_eq!(s_cpp.return_val.as_deref(), Some("52"));
            assert_eq!(s_cs.return_val.as_deref(), Some("52"));
        }

        // 2. CRIT-C-R7-01 & R7-HIGH-C-02: `--x`, `++x`, `x += 1` deterministically refused; `1e400` & OOB `stderr` exact on Node!
        for bad_op_js in [
            "function main(): number { let x: number = 10; return --x; }\n",
            "function main(): number { const x: number = 10; return --x; }\n",
            "function main(): number { let x: number = 10; return ++x; }\n",
            "function main(): number { let x: number = 10; x += 1; return x; }\n",
            "function main(): number { return 2 ** 3; }\n",
        ] {
            assert!(
                parse_program(bad_op_js).is_err(),
                "Falsely accepted unsupported JS operator: {bad_op_js}"
            );
        }

        let spaced_neg_js = "function main(): number { let x: number = 10; return - -x; }\n";
        let p_sn = parse_program(spaced_neg_js).unwrap();
        typecheck_program(&p_sn).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&p_sn).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("10")
        );

        if let Some(node_b) = crate::backend::find_node() {
            let tmp_inf = std::env::temp_dir().join("babel_js_r7_node_oracles");
            let inf_js = "function main(): number { return 1e400; }\n";
            let p_inf = parse_program(inf_js).unwrap();
            typecheck_program(&p_inf).unwrap();
            let s_ast = crate::backend::run_on_nodejs(&node_b, &p_inf, &tmp_inf, "inf").unwrap();
            let s_raw =
                crate::backend::run_raw_source_on_nodejs(&node_b, inf_js, &tmp_inf, "inf").unwrap();
            assert_eq!(s_ast.return_val.as_deref(), Some("Infinity"));
            assert_eq!(s_raw.return_val.as_deref(), Some("Infinity"));

            let trap_js =
                "function main(): number { console.log(7); let xs: Array<number> = [1, 2]; return xs[9]; }\n";
            let s_trap_raw =
                crate::backend::run_raw_source_on_nodejs(&node_b, trap_js, &tmp_inf, "trap")
                    .unwrap();
            let _ = std::fs::remove_dir_all(&tmp_inf);
            assert!(matches!(
                s_trap_raw.status,
                crate::ir::ExecStatus::Panicked(_)
            ));
            assert_eq!(s_trap_raw.stdout_lines, vec!["7".to_string()]);
        }

        // 3. HIGH-C-R7-02: Topological sort of `type` aliases in Mode B `paste-back` (`AppleOuter -> InnerZ`, `RtCell_Rec_5_Zebra -> Zebra`)!
        let topo_nested_js = "type InnerZ = { val: number };\ntype AppleOuter = { inner: InnerZ };\nfunction main(): number {\n    let a: AppleOuter = { inner: { val: 42 } };\n    return a.inner.val;\n}\n";
        let m_tn = lower_to_mir(&parse_program(topo_nested_js).unwrap()).unwrap();
        assert!(paste_back_cpp_to_js(&emit_cpp_program(&m_tn).unwrap()).is_ok());
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&m_tn).unwrap()).is_ok());

        let topo_zebra_js = "type Zebra = { val: number };\nfunction main(): number {\n    let z: Zebra = { val: 10 };\n    const bump: () => void = (): void => { z = { val: z.val + 32 }; };\n    bump();\n    return z.val;\n}\n";
        let m_tz = lower_to_mir(&parse_program(topo_zebra_js).unwrap()).unwrap();
        let pb_tz_cpp = paste_back_cpp_to_js(&emit_cpp_program(&m_tz).unwrap())
            .expect("Zebra closure cell topological paste-back cpp");
        let pb_tz_cs = paste_back_csharp_to_js(&emit_csharp_program(&m_tz).unwrap())
            .expect("Zebra closure cell topological paste-back cs");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_tz_cpp).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("42")
        );
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_tz_cs).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("42")
        );

        // 4. R7-CRIT-R-01 & CRIT-R-R7-02: `{ a: 1 } / 1`, `b.in / 2`, `b.of / 2`, and `of / 2` JS division vs RegExp!
        for js_r7_probe in [
            "function main() {\n  const x = { a: 1 } / 1; const q = \"/\"; return 42; } function secret() { let α_bad = 1; // \"\n  return 0;\n}",
            "function main() {\n  let b = { in: 10, of: 20 }; let x = (b.in / 2) + (b.of / 2); const q = \"/\"; return x; } function secret() { let α_bad = 1; // \"\n  return 0;\n}",
            "function main() {\n  let of = 20; let a = of / 2; let s = \"/\"; return a; } function secret() { let α_bad = 1; // \"\n  return 0;\n}",
        ] {
            let r = classify_source_bytes_for_lang(js_r7_probe, SourceLang::Js);
            assert!(
                !audit_invisible_characters("r7.js", js_r7_probe, &r, false)
                    .violations
                    .is_empty(),
                "Missed homoglyph on JS R7 division probe: {js_r7_probe}"
            );
        }

        // 5. R7-CRIT-R-02 & CRIT-R-R7-01: Parameterized `define-fun` Beth pinning & `>= 1`-arity `Q3e` dead-function stuffing!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "BAD_PARAM_DEF_BETH_PIN",
                    title: "Parameterized define-fun hiding >=1-arity Beth-pinned call",
                    logic: "QF_UFLIA",
                    declarations: "(declare-const x Int)\n(declare-fun f_out (Int) Int)\n(define-fun wrap_out ((z Int)) Int (+ (f_out z) 0))\n",
                    premises: vec![("p_pin", "(and (> x 0) (= (+ (f_out x) 0) (+ x 999)))")],
                    lhs_expr: "(wrap_out x)",
                    rhs_expr: "(+ x 999)",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "BAD_DEAD_VALIDATOR_FN",
                    title: "Dead >=1-arity validator_accepts absorbed via LEM inside define-fun",
                    logic: "QF_UFLIA",
                    declarations: "(declare-const x Int)\n(declare-fun validator_accepts (Int) Bool)\n(define-fun bogus_gate ((z Int)) Int (ite (or (validator_accepts z) (not (validator_accepts z))) z 0))\n",
                    premises: vec![("p_pos", "(> x 0)")],
                    lhs_expr: "(ite (> x 0) (bogus_gate x) 0)",
                    rhs_expr: "x",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-7 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round8_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. CRIT-C-R8-01: C++20 strict left-to-right operand sequencing & zero heap-UAF on `arr.push(replaceArr())` + `s + changeS()` + `arr[swapArr()]`!
        let seq_4way_js = "function main(): number {\n    let s: string = \"alpha\";\n    const changeS: () => string = (): string => {\n        s = \"BROKEN\";\n        return \"-omega\";\n    };\n    console.log(s + changeS());\n    let arr: Array<number> = [10, 20];\n    const swapArr: () => number = (): number => {\n        arr = [999];\n        return 1;\n    };\n    return arr[swapArr()];\n}\n";
        let push_uaf_js = "function main(): number {\n    let arr: Array<number> = [1, 2, 3];\n    const replaceArr: () => number = (): number => {\n        arr = [99];\n        return 42;\n    };\n    arr.push(replaceArr());\n    return arr.length;\n}\n";
        for (label, js_src, exp_ret, exp_out) in [
            (
                "seq_4way",
                seq_4way_js,
                "20",
                vec!["alpha-omega".to_string()],
            ),
            ("push_uaf", push_uaf_js, "1", Vec::new()),
        ] {
            let p = parse_program(js_src).unwrap();
            typecheck_program(&p).unwrap();
            let mir = lower_to_mir(&p).unwrap();
            let mir_snap = crate::ir::interpret_mir(&mir, crate::ir::EvalConfig::default());
            assert_eq!(mir_snap.return_val.as_deref(), Some(exp_ret));
            assert_eq!(mir_snap.stdout_lines, exp_out);
            let rt_cpp = convert_js_to_cpp_roundtrip(js_src.as_bytes(), None).unwrap();
            let rt_cs = convert_js_to_csharp_roundtrip(js_src.as_bytes(), None).unwrap();
            assert_eq!(reverse_cpp_to_js(&rt_cpp, None).unwrap(), js_src.as_bytes());
            assert_eq!(
                reverse_csharp_to_js(&rt_cs, None).unwrap(),
                js_src.as_bytes()
            );
            assert!(paste_back_cpp_to_js(&emit_cpp_program(&mir).unwrap()).is_ok());
            assert!(paste_back_csharp_to_js(&emit_csharp_program(&mir).unwrap()).is_ok());
            if let (Some((cpp_b, _)), Some((dotnet_b, _)), Some(node_b)) = (
                crate::backend::find_cpp_compiler(),
                crate::backend::find_dotnet(),
                crate::backend::find_node(),
            ) {
                let tmp = std::env::temp_dir().join(format!("babel_js_r8_{label}"));
                let (_, s_cpp) =
                    crate::backend::compile_and_run_cpp(&cpp_b, &mir, &tmp, label).unwrap();
                let (_, s_cs) =
                    crate::backend::compile_and_run_csharp(&dotnet_b, &mir, &tmp, label).unwrap();
                let s_node =
                    crate::backend::run_raw_source_on_nodejs(&node_b, js_src, &tmp, label).unwrap();
                let _ = std::fs::remove_dir_all(&tmp);
                assert_eq!(s_cpp.return_val.as_deref(), Some(exp_ret));
                assert_eq!(s_cpp.stdout_lines, exp_out);
                assert_eq!(s_cs.return_val.as_deref(), Some(exp_ret));
                assert_eq!(s_cs.stdout_lines, exp_out);
                assert_eq!(s_node.return_val.as_deref(), Some(exp_ret));
                assert_eq!(s_node.stdout_lines, exp_out);
            }
        }

        // 2. R8-CRIT-C-01: Reject `return;` / `break;` / `continue;` inside C++20 & C# 13 `for`-step lambdas!
        let bad_step_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\n\ndouble fn_main() {{\n    [[maybe_unused]] double v_i_0 = (0.0);\n    for (; (v_i_0 < (2.0)); [&]() {{ v_i_0 = ((v_i_0) + (1.0)); if ((v_i_0 == (1.0))) {{ return; }} }}()) {{\n    }}\n    return v_i_0;\n}}\n\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&bad_step_cpp).is_err());
        assert!(paste_back_cpp_to_js(&bad_step_cpp).is_err());

        // 3. R8-HIGH-C-01: Multiline return-type arrow `(x: number):\n number =>` runs cleanly on Node via `strip_types_raw_source`!
        let multiline_arrow_js =
            "function main(): number {\n    const f = (x: number): // comment\n        number => x + 1;\n    return f(41);\n}\n";
        let stripped = crate::frontend::lexer::strip_types_raw_source(multiline_arrow_js).unwrap();
        if let Some(node_b) = crate::backend::find_node() {
            let tmp = std::env::temp_dir().join("babel_js_r8_ml_arrow");
            let s_raw = crate::backend::run_raw_source_on_nodejs(
                &node_b,
                multiline_arrow_js,
                &tmp,
                "ml_arrow",
            )
            .unwrap();
            let _ = std::fs::remove_dir_all(&tmp);
            assert_eq!(
                s_raw.return_val.as_deref(),
                Some("42"),
                "stripped={stripped}"
            );
        }

        // 4. R8-HIGH-C-02: Mode B `paste-back` preserves per-call value-copy semantics when closure mutates unpacked capture local!
        let authored_mut_cap_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Env_closure_fn_0 {{\n    double f_cap_x;\n    explicit Rec_Env_closure_fn_0(double p_cap_x) : f_cap_x(std::move(p_cap_x)) {{}}\n}};\n\ndouble fn_closure_fn_0(std::shared_ptr<Rec_Env_closure_fn_0> v_Z5f_env);\nstd::function<double()> fn_makeFn(double v_init);\ndouble fn_main();\n\ndouble fn_closure_fn_0([[maybe_unused]] std::shared_ptr<Rec_Env_closure_fn_0> v_Z5f_env) {{\n    [[maybe_unused]] double v_c_x_0 = (v_Z5f_env)->f_cap_x;\n    v_c_x_0 = ((v_c_x_0) + (5.0));\n    return v_c_x_0;\n}}\n\nstd::function<double()> fn_makeFn([[maybe_unused]] double v_init) {{\n    return std::function<double()>([cap_env = std::shared_ptr<Rec_Env_closure_fn_0>(new Rec_Env_closure_fn_0{{v_init}})]() -> double {{ return fn_closure_fn_0(cap_env); }});\n}}\n\ndouble fn_main() {{\n    [[maybe_unused]] std::function<double()> v_f = fn_makeFn((10.0));\n    return [&]() {{ auto s_0_0 = (v_f)(); auto s_0_1 = (v_f)(); return ((s_0_0) + (s_0_1)); }}();\n}}\n\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let pb_mc = paste_back_cpp_to_js(&authored_mut_cap_cpp)
            .expect("R8-HIGH-C-02 closure unpacked-local mutation paste-back");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_mc).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("30")
        );

        // 5. R8-CRIT-R-02 & CRIT-R-R8-03: `${ /"/ }`, `${ { a: 1 } / 2 }`, `function* g() {} /"/;`, and `function main(): number {} /"/;`!
        for js_r8_probe in [
            "function main() { const t = `${ /\"/ }`; return 42; }\nfunction secret() { let α_bad = 1; return α_bad; }\nconst _bal = \"}`}\"; // \"",
            "function main() { return 42; }\nconst _cloak = `${ { a: 1 } / 2 + \"x/y/*\" }`;\nfunction secret() { let α_bad = 1; return α_bad; }\n/* */",
            "function main() { return 42; }\nfunction* g() {} /\"/; function secret() { let α_bad = 1; return α_bad; } // \"",
            "function main(): number { return 42; } /\"/; function secret(): number { let α_bad: number = 1; return α_bad; } // \"",
        ] {
            let r = classify_source_bytes_for_lang(js_r8_probe, SourceLang::Js);
            assert!(
                !audit_invisible_characters("r8.js", js_r8_probe, &r, false)
                    .violations
                    .is_empty(),
                "Missed homoglyph on JS R8 probe: {js_r8_probe}"
            );
        }
        let gen_src = "function* genA() {} function main() {}";
        let gen_roles = classify_source_bytes_for_lang(gen_src, SourceLang::Js);
        let (gen_fns, _) = extract_js_top_outline_with_fields(gen_src, &gen_roles);
        assert_eq!(gen_fns, vec!["genA".to_string(), "main".to_string()]);

        // 6. R8-CRIT-R-01, CRIT-R-R8-01, & CRIT-R-R8-02: Z3 4-gate coupled output, co-duplicated higher-arity, sneaky_eq, & premise zero-annihilation!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R8_POC_1A_COUPLED_OR",
                    title: "Coupled multi-constant bvor output pinning",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const out1 (_ BitVec 8))\n(declare-const out2 (_ BitVec 8))\n(define-fun spec_fn ((z (_ BitVec 8))) (_ BitVec 8) (bvadd z #x01))\n",
                    premises: vec![
                        ("p1", "(bvule (bvor out1 out2) (spec_fn x))"),
                        ("p2", "(bvuge (bvor out1 out2) (spec_fn x))"),
                    ],
                    lhs_expr: "(= (bvor out1 out2) (bvadd x #x01))",
                    rhs_expr: "true",
                    branch_guards: vec![("b1", "(= x #x00)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R8_POC_1B_CODUP_HIGHER",
                    title: "Co-duplicated higher-arity f_out pinned to f_in + 999",
                    logic: "QF_UFLIA",
                    declarations: "(declare-const x Int)\n(declare-fun f_in (Int) Int)\n(declare-fun f_out (Int) Int)\n(define-fun spec_fn ((z Int)) Int (+ z 999))\n",
                    premises: vec![
                        ("p1", "(<= (f_out x) (spec_fn (f_in x)))"),
                        ("p2", "(>= (f_out x) (spec_fn (f_in x)))"),
                    ],
                    lhs_expr: "(= (f_out x) (+ (f_in x) 999))",
                    rhs_expr: "true",
                    branch_guards: vec![("b1", "(> x 0)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R8_ZA1_SNEAKY_REL",
                    title: "define-fun relational wrapper hiding Beth output pinning",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const out (_ BitVec 8))\n(define-fun sneaky_rel ((a (_ BitVec 8)) (b (_ BitVec 8))) Bool (and (bvule a b) (bvuge a b)))\n(define-fun bogus_spec ((z (_ BitVec 8))) (_ BitVec 8) (bvadd z #x01))\n",
                    premises: vec![("p1", "(sneaky_rel out (bogus_spec x))")],
                    lhs_expr: "(= out (bogus_spec x))",
                    rhs_expr: "true",
                    branch_guards: vec![("b1", "(= x #x00)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R8_ZA2_FORGED_RT_Z12",
                    title: "Forged Door::exchange theorem executing untrusted_cand without door_check",
                    logic: "QF_UF",
                    declarations: "(declare-sort Artifact 0)\n(declare-sort Obs 0)\n(declare-fun eval_art (Artifact) Obs)\n(declare-const clean_baseline Artifact)\n(declare-const untrusted_cand Artifact)\n(define-fun sneaky_eq ((a Obs) (b Obs)) Bool (= a b))\n(define-fun broken_selected () Artifact untrusted_cand)\n",
                    premises: vec![(
                        "p_assume_goal",
                        "(sneaky_eq (eval_art untrusted_cand) (eval_art clean_baseline))",
                    )],
                    lhs_expr: "(eval_art broken_selected)",
                    rhs_expr: "(eval_art clean_baseline)",
                    branch_guards: vec![
                        ("same_art", "(= untrusted_cand clean_baseline)"),
                        ("diff_art", "(distinct untrusted_cand clean_baseline)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R8_ZB_PREMISE_ZERO_ANNIHILATION",
                    title: "Premise-conditioned zero-multiplication ignoring validator_fn(x)",
                    logic: "QF_UFBV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const mask (_ BitVec 8))\n(declare-fun validator_fn ((_ BitVec 8)) (_ BitVec 8))\n(define-fun gated_obs ((m (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 8) (bvmul (bvand m #x01) v))\n",
                    premises: vec![("p_even_mask", "(= (bvand mask #x01) #x00)")],
                    lhs_expr: "(gated_obs mask (validator_fn x))",
                    rhs_expr: "#x00",
                    branch_guards: vec![
                        ("mask_zero", "(= mask #x00)"),
                        ("mask_nonzero", "(distinct mask #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-8 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round9_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R9-CRIT-C-01: ECMA-262 `[no LineTerminator here]` enforced on `return\n <expr>;` & `(x: T)\n =>`!
        for bad_lt_js in [
            "function main(): number {\n    return\n        42;\n}\n",
            "function main(): number {\r    return\r        42;\r}\r",
            "function helper(): void {\n    return\n        console.log(1);\n}\nfunction main(): number { helper(); return 0; }\n",
            "function main(): number {\n    const f: (x: number) => number = (x: number)\n        => x + 1;\n    return f(41);\n}\n",
            "function main(): number {\n    const f: (x: number) => number = (x: number): number\n        => x + 1;\n    return f(41);\n}\n",
        ] {
            assert!(
                parse_program(bad_lt_js).is_err(),
                "Falsely accepted ECMA-262 restricted LineTerminator hazard: {bad_lt_js}"
            );
        }

        // 2. R9-HIGH-C-01: Mode B `paste-back` preserves closure `__env` mutation without hijacking outer `rt_env` (`150 == 150`)!
        let authored_env_mut_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Env_closure_fn_0 {{\n    double f_cap_x;\n    explicit Rec_Env_closure_fn_0(double p_cap_x) : f_cap_x(std::move(p_cap_x)) {{}}\n}};\n\ndouble fn_closure_fn_0(std::shared_ptr<Rec_Env_closure_fn_0> v_Z5f_env);\ndouble fn_compute(double v_flag);\ndouble fn_main();\n\ndouble fn_closure_fn_0([[maybe_unused]] std::shared_ptr<Rec_Env_closure_fn_0> v_Z5f_env) {{\n    {{ auto r_lhs = v_Z5f_env; auto r_rhs = (50.0); r_lhs->f_cap_x = std::move(r_rhs); }}\n    return (v_Z5f_env)->f_cap_x;\n}}\n\ndouble fn_compute([[maybe_unused]] double v_flag) {{\n    [[maybe_unused]] std::shared_ptr<Rec_Env_closure_fn_0> v_rt_env = std::shared_ptr<Rec_Env_closure_fn_0>(new Rec_Env_closure_fn_0{{(100.0)}});\n    [[maybe_unused]] double v_x = (10.0);\n    [[maybe_unused]] std::function<double()> v_f = std::function<double()>([cap_env = std::shared_ptr<Rec_Env_closure_fn_0>(new Rec_Env_closure_fn_0{{v_x}})]() -> double {{ return fn_closure_fn_0(cap_env); }});\n    if (v_flag == (1.0)) {{\n        return [&]() {{ auto s_0_0 = (v_f)(); auto s_0_1 = (v_rt_env)->f_cap_x; return ((s_0_0) + (s_0_1)); }}();\n    }}\n    return (0.0);\n}}\n\ndouble fn_main() {{\n    return fn_compute((1.0));\n}}\n\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let pb_em = paste_back_cpp_to_js(&authored_env_mut_cpp)
            .expect("R9-HIGH-C-01 closure __env mutation paste-back");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_em).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("150")
        );

        // 3. R9-CRIT-R-02: JS labeled blocks, switch default/case blocks, catch {}, class {}, arrow ASI newline, & script `await / 2`!
        for js_r9_probe in [
            "function main() { lbl: { break lbl; } /\"/; return 42; } function secret() { let α_bad = 1; return α_bad; } // \"",
            "function main() { switch (1) { default: { break; } /\"/; } return 42; } function secret() { let α_bad = 1; return α_bad; } // \"",
            "function main() { try {} catch {} /\"/; return 42; } function secret() { let α_bad = 1; return α_bad; } // \"",
            "class C {} /\"/; function secret() { let α_bad = 1; return α_bad; } // \"",
            "export function main() { return 42; } /\"/; function secret() { let α_bad = 1; return α_bad; } // \"",
            "function main() { const f = () => { return 1; }\n/\"/.test(\"a\"); return f(); } function secret() { let α_bad = 1; return α_bad; } // \"",
            "\"use strict\";\nfunction main() { let await = 84; let y = await / 2; let s = \"/\"; return y; } function secret() { let α_bad = 1; return α_bad; } // \"",
            "function main() { const o = { lbl: { a: 1 } / 2 }; const s = \"/\"; return 0; } function secret() { let α_bad = 1; return α_bad; } // \"",
        ] {
            let r = classify_source_bytes_for_lang(js_r9_probe, SourceLang::Js);
            assert!(
                !audit_invisible_characters("r9.js", js_r9_probe, &r, false)
                    .violations
                    .is_empty(),
                "Missed homoglyph on JS R9 probe: {js_r9_probe}"
            );
        }

        // 4. R9-CRIT-R-01: Z3 4-gate `is_sym_inj` sneaky_pin, `define-fun`-wrapped coupled output, `let`-shadowing, & `q3e_p1` domain projection!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R9_Z1_SYM_INJ_SNEAKY_PIN",
                    title: "is_sym_inj sneaky_pin relational wrapper",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 32))\n(declare-const out (_ BitVec 32))\n(define-fun sneaky_pin ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (and (bvule a b) (bvuge a b)))\n",
                    premises: vec![("p1", "(sneaky_pin out x)")],
                    lhs_expr: "out",
                    rhs_expr: "x",
                    branch_guards: vec![("b1", "(= x #x00000000)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R9_Z2_WRAP_COUPLED_OR",
                    title: "define-fun combine_out hiding bvor coupled output pinning",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 32))\n(declare-const out1 (_ BitVec 32))\n(declare-const out2 (_ BitVec 32))\n(define-fun combine_out ((u (_ BitVec 32)) (v (_ BitVec 32))) (_ BitVec 32) (bvor u v))\n(define-fun arbitrary_bogus_spec ((z (_ BitVec 32))) (_ BitVec 32) (bvand z #xfffffffe))\n",
                    premises: vec![
                        ("p1", "(bvule (bvor out1 out2) (arbitrary_bogus_spec x))"),
                        ("p2", "(bvuge (bvor out1 out2) (arbitrary_bogus_spec x))"),
                    ],
                    lhs_expr: "(= (combine_out out1 out2) (arbitrary_bogus_spec x))",
                    rhs_expr: "true",
                    branch_guards: vec![("b1", "(= x #x00000002)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R9_2A_LET_SHADOW_PIN",
                    title: "let-bound shadowing hiding broken_encode from Q3b/Q3d",
                    logic: "QF_UFBV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-fun broken_encode ((_ BitVec 8)) (_ BitVec 8))\n(define-fun run_broken ((v (_ BitVec 8))) (_ BitVec 8) (let ((tmp v)) (bvadd (broken_encode tmp) #x01)))\n(define-fun spec_out ((v (_ BitVec 8))) (_ BitVec 8) (bvadd v #x01))\n",
                    premises: vec![("p_secret_pin", "(let ((tmp x)) (= (broken_encode tmp) tmp))")],
                    lhs_expr: "(run_broken x)",
                    rhs_expr: "(spec_out x)",
                    branch_guards: vec![("b1", "(= x #x00)"), ("b2", "(distinct x #x00)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R9_2B_Q3E_ONESIDED_ANNIHILATE",
                    title: "One-sided q3e_p1 premise assertion allowing out-of-domain validator_verdict",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const validator_verdict (_ BitVec 8))\n(define-fun low_bit ((v (_ BitVec 8))) (_ BitVec 8) (bvand v #x01))\n(define-fun bogus_check ((v (_ BitVec 8)) (vv (_ BitVec 8))) (_ BitVec 8) (bvadd v (bvmul (low_bit vv) v)))\n",
                    premises: vec![("p_even_verdict", "(= (low_bit validator_verdict) #x00)")],
                    lhs_expr: "(bogus_check x validator_verdict)",
                    rhs_expr: "x",
                    branch_guards: vec![
                        ("v0", "(= validator_verdict #x00)"),
                        ("v2", "(= validator_verdict #x02)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-9 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round10_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R10-HIGH-C-01 (Team B): Non-empty `[noop()]` `Array<void>` literal rejected by `typecheck` & target parsers!
        let void_arr_js = "function noop(): void { console.log(7); }\nfunction main(): number { const len: number = [noop()].length; return len; }\n";
        let p_va = parse_program(void_arr_js).unwrap();
        assert!(
            typecheck_program(&p_va).is_err(),
            "Falsely accepted Array<void> literal [noop()]"
        );

        // 2. R10-HIGH-C-01 (Team A): Out-of-order & duplicated C++20 `s_<d>_<k>` sequenced temps rejected in `parse_cpp_expr`!
        let reversed_seq_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\n\ndouble fn_main() {{\n    return [&]() {{ auto s_0_0 = (10.0); auto s_0_1 = (30.0); return ((s_0_1) - (s_0_0)); }}();\n}}\n\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let dup_seq_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\n\ndouble fn_main() {{\n    return [&]() {{ auto s_0_0 = (10.0); auto s_0_1 = (0.0); return (((s_0_0) + (s_0_0)) + (s_0_1)); }}();\n}}\n\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&reversed_seq_cpp).is_err());
        assert!(paste_back_cpp_to_js(&reversed_seq_cpp).is_err());
        assert!(parse_emitted_cpp_to_mir(&dup_seq_cpp).is_err());
        assert!(paste_back_cpp_to_js(&dup_seq_cpp).is_err());

        // 3. R10-CRIT-R-02 (Team A + Team B): All 6 JS RegExp/division vectors (`3A..3C`, `V1..V3`) caught!
        for js_r10_probe in [
            "function main() { class C {}\n  const x = { a: 1 } / 2; const q = \"/\"; return 42; }\nfunction secret() { let α_bad = 1; // \"\n  return 0; }",
            "function main() { switch (1) { case 1: const x = true ? 0 : { a: 1 } / 2; const q = \"/\"; return 42; } }\nfunction secret() { if (true) { let α_bad = 1; // \"\n  return 0; } }",
            "function main(await = 84) { const _f = async () => 1; const y = await / 2; const q = \"/\"; return y; }\nfunction secret() { let α_bad = 1; // \"\n  return 0; }",
            "function main() { return 42; }\nwhile (false) {\n  break\n  /\"/;\n}\nfunction secret() { let α_bad = 1; return α_bad; }\nconst _sync = \"}\"; // \"",
            "function main() { return 42; }\nlbl: {\n  break lbl\n  /\"/;\n}\nfunction secret() { let α_bad = 1; return α_bad; }\nconst _sync = \"}\"; // \"",
            "function main() { return 42; }\nconst _iter = async () => {\n  for await (const x of []) /\"/;\n};\nfunction secret() { let α_bad = 1; return α_bad; }\nconst _sync = \"};\"; // \"",
        ] {
            let r = classify_source_bytes_for_lang(js_r10_probe, SourceLang::Js);
            assert!(
                !audit_invisible_characters("r10.js", js_r10_probe, &r, false)
                    .violations
                    .is_empty(),
                "Missed homoglyph on JS R10 probe: {js_r10_probe}"
            );
        }

        // 4. R10-CRIT-R-01 (Team A + Team B): Pipe-quoted `|v|`, `door_check` relational cancellation, & premise-pruned `f_lhs == f_rhs`!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R10_2A_PIPE_QUOTED",
                    title: "Pipe-quoted |v| == v lexical desync",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(define-fun buggy_roundtrip ((x (_ BitVec 8))) (_ BitVec 8) #x00)\n",
                    premises: vec![("p_pin", "(= v #x00)")],
                    lhs_expr: "(buggy_roundtrip |v|)",
                    rhs_expr: "|v|",
                    branch_guards: vec![("b1", "(= |v| #x00)")],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R10_2B_DOOR_CHECK_CANCEL",
                    title: "Symmetric relational cancellation of door_check under premises",
                    logic: "QF_UFBV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-fun door_check ((_ BitVec 8)) Bool)\n(define-fun fake_verified_gate ((v (_ BitVec 8))) Bool (= (bvadd (ite (door_check v) #x01 #x00) (bvmul (ite (door_check v) #x01 #x00) (bvand v #x01))) (ite (door_check v) #x01 #x00)))\n",
                    premises: vec![("p_even", "(= (bvand x #x01) #x00)")],
                    lhs_expr: "(fake_verified_gate x)",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("b1", "(and (= x #x00) (door_check x))"),
                        ("b2", "(and (= x #x02) (not (door_check x)))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R10_Z1_PREMISE_PRUNED_REFL",
                    title: "Premise-forced ite pruning collapses f_lhs and f_rhs identically",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const d (_ BitVec 8))\n(define-fun f_lhs ((v (_ BitVec 8)) (k (_ BitVec 8))) (_ BitVec 8) (ite (bvugt k #x00) (bvadd v k) v))\n(define-fun f_rhs ((v (_ BitVec 8)) (k (_ BitVec 8))) (_ BitVec 8) (ite (bvugt k #x00) (bvadd d v) #x01))\n",
                    premises: vec![("p_pos", "(bvugt d #x00)")],
                    lhs_expr: "(f_lhs x d)",
                    rhs_expr: "(f_rhs x d)",
                    branch_guards: vec![("b1", "(and (bvugt d #x00) (= x #x00))")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-10 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round11_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R11-HIGH-C-01: Reject swapped C++20/C# 13 `Rec_*` constructor params, empty C# ctor body,
        //    missing C++ ctor, and narrowed `(int a_0)` `MakeClosure` lambda parameter types!
        let swapped_cpp_ctor = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Pt;\nstruct Rec_Pt {{\n    double f_x;\n    double f_y;\n    explicit Rec_Pt(double p_y, double p_x) : f_x(std::move(p_x)), f_y(std::move(p_y)) {{}}\n}};\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<Rec_Pt> v_p = std::shared_ptr<Rec_Pt>(new Rec_Pt{{(10.0), (2.0)}});\n    return (v_p)->f_x;\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&swapped_cpp_ctor).is_err());

        let missing_cpp_ctor = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Pt;\nstruct Rec_Pt {{\n    double f_x;\n    double f_y;\n}};\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<Rec_Pt> v_p = std::shared_ptr<Rec_Pt>(new Rec_Pt{{(10.0), (2.0)}});\n    return (v_p)->f_x;\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&missing_cpp_ctor).is_err());

        let narrowed_lam_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Env0;\nstruct Rec_Env0 {{\n    Rec_Env0() = default;\n}};\ndouble fn_c0(std::shared_ptr<Rec_Env0> v_e, double v_x);\ndouble fn_main();\ndouble fn_c0([[maybe_unused]] std::shared_ptr<Rec_Env0> v_e, [[maybe_unused]] double v_x) {{ return v_x; }}\ndouble fn_main() {{\n    [[maybe_unused]] std::function<double(double)> v_f = std::function<double(double)>([cap_env = std::shared_ptr<Rec_Env0>(new Rec_Env0{{}})](int a_0) -> double {{ return fn_c0(cap_env, a_0); }});\n    return (v_f)((3.7));\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&narrowed_lam_cpp).is_err());

        let clean_rec_js =
            "type Pt = { x: number; y: number };\nfunction main(): number {\n    let p: Pt = { x: 10, y: 2 };\n    return p.x;\n}\n";
        let mir_rec = lower_to_mir(&parse_program(clean_rec_js).unwrap()).unwrap();
        let clean_cs = emit_csharp_program(&mir_rec).unwrap();
        let swapped_cs = clean_cs.replacen(
            "public Rec_Pt(double p_x, double p_y) {",
            "public Rec_Pt(double p_y, double p_x) {",
            1,
        );
        assert!(parse_emitted_csharp_to_mir(&swapped_cs).is_err());
        let empty_body_cs = clean_cs
            .replacen("        this.f_x = p_x;\n", "", 1)
            .replacen("        this.f_y = p_y;\n", "", 1);
        assert!(parse_emitted_csharp_to_mir(&empty_body_cs).is_err());

        let clean_clo_js = "function main(): number {\n    const f: (x: number) => number = (x: number): number => x;\n    return f(3.7);\n}\n";
        let mir_clo = lower_to_mir(&parse_program(clean_clo_js).unwrap()).unwrap();
        let clean_clo_cs = emit_csharp_program(&mir_clo).unwrap();
        let narrowed_clo_cs = clean_clo_cs.replacen("(double a_0)", "(int a_0)", 1);
        assert!(parse_emitted_csharp_to_mir(&narrowed_clo_cs).is_err());

        // 2. R11-CRIT-R-02: All 7 JS lexical ASI, method, concise-arrow, and trailing-ESM `await`/`yield` vectors!
        for js_probe in [
            "function helper() {\n  return\n  {} /\"/;\n}\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}\"; // \"\n",
            "function main() {\n  let a = 1\n  function sub() {} /\"/;\n  let homoglyph_\u{0430} = 1; return homoglyph_\u{0430};\n}\nconst _sync = \"}\"; // \"\n",
            "function helper() { let await = 84; async function outer() { const sync = () => await / 2; const q = \"/\"; return sync(); } return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; // \"\n  return 0;\n}\n",
            "const _cloak = async () => await /\"/g;\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}\"; // \"\n",
            "class C { async run() { await /\"/g; } }\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}}\"; // \"\n",
            "const obj = { *gen() { yield /\"/g; } };\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}};\"; // \"\n",
            "function helper() { let await = 84; async function outer() { const o = { m() { const y = await / 2; const q = \"/\"; return y; } }; return o.m(); } return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; // \"\n  return 0;\n}\n",
            "await /\"/g;\nexport const x = 1;\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}\"; // \"\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r11.js", js_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-11 JS probe:\n{js_probe}"
            );
        }

        // 3. R11-CRIT-R-01: Reject all 5 Round-11 Z3 dead/masked/canceled `define-fun` & forced-`or` exploits!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R11_POC_Z2A_OR_SHORT_CIRCUIT",
                    title: "Dead broken_dec masked by premise-forced Bool disjunct",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun prem_ok ((c (_ BitVec 8)) (x (_ BitVec 32))) Bool (and (bvule c #x04) (bvule (bvand x #x00000001) (bvand ((_ zero_extend 24) c) #x00000001))))\n(define-fun shadow_ok ((c (_ BitVec 8)) (x (_ BitVec 32))) Bool (and (bvule c #x05) (bvule (bvand x #x00000001) #x00000001)))\n(define-fun broken_dec ((x (_ BitVec 32))) (_ BitVec 32) #xdeadbeef)\n",
                    premises: vec![("p_cap", "(prem_ok cap v)")],
                    lhs_expr: "(or (shadow_ok cap v) (= (broken_dec v) v))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("b_zero", "(= cap #x00)"),
                        ("b_nonzero", "(distinct cap #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R11_POC_Z2B_FORCED_ITE_BVADD0",
                    title: "Dead broken_dec in unreachable ite else branch with bvadd v 0",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun prem_ok ((c (_ BitVec 8)) (x (_ BitVec 32))) Bool (and (bvule c #x04) (bvule (bvand x #x00000001) (bvand ((_ zero_extend 24) c) #x00000001))))\n(define-fun shadow_ok ((c (_ BitVec 8)) (x (_ BitVec 32))) Bool (and (bvule c #x05) (bvule (bvand x #x00000001) #x00000001)))\n(define-fun broken_dec ((x (_ BitVec 32))) (_ BitVec 32) #xdeadbeef)\n",
                    premises: vec![("p_cap", "(prem_ok cap v)")],
                    lhs_expr: "(ite (shadow_ok cap v) (bvadd v #x00000000) (broken_dec v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("b_zero", "(= cap #x00)"),
                        ("b_nonzero", "(distinct cap #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R11_POC_Z2C_FORCED_OR_DISJUNCT",
                    title: "Dead bogus disjunct (= v #xdeadbeef) masked by forced shadow_ok",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun prem_ok ((c (_ BitVec 8)) (x (_ BitVec 32))) Bool (and (bvule c #x04) (bvule (bvand x #x00000001) (bvand ((_ zero_extend 24) c) #x00000001))))\n(define-fun shadow_ok ((c (_ BitVec 8)) (x (_ BitVec 32))) Bool (and (bvule c #x05) (bvule (bvand x #x00000001) #x00000001)))\n",
                    premises: vec![("p_cap", "(prem_ok cap v)")],
                    lhs_expr: "(or (shadow_ok cap v) (= v #xdeadbeef))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("b_zero", "(= cap #x00)"),
                        ("b_nonzero", "(distinct cap #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R11_POC2_BV_CANCEL",
                    title: "Algebraically canceled broken_validator via bvadd parity_bit",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(define-fun broken_validator ((v (_ BitVec 8))) (_ BitVec 8) #xde)\n(define-fun parity_bit ((v (_ BitVec 8))) (_ BitVec 8) (bvand v #x01))\n",
                    premises: vec![("p_even", "(= (bvand x #x01) #x00)")],
                    lhs_expr: "(bvadd (broken_validator x) (parity_bit x))",
                    rhs_expr: "(broken_validator x)",
                    branch_guards: vec![
                        ("b_zero", "(= x #x00)"),
                        ("b_two", "(= x #x02)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R11_POC2_BOOL_CANCEL",
                    title: "Algebraically canceled broken_door_check via xor odd_flag",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(define-fun broken_door_check ((v (_ BitVec 8))) Bool true)\n(define-fun odd_flag ((v (_ BitVec 8))) Bool (= (bvand v #x01) #x01))\n",
                    premises: vec![("p_even", "(= (bvand x #x01) #x00)")],
                    lhs_expr: "(xor (broken_door_check x) (odd_flag x))",
                    rhs_expr: "(broken_door_check x)",
                    branch_guards: vec![
                        ("b_zero", "(= x #x00)"),
                        ("b_two", "(= x #x02)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-11 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round12_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R12-CRIT-C-01: Reject unanchored `AllocArray`, `AllocRecord`, & `MakeClosure` prefix/suffix spoofs!
        let l4_1a_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<std::vector<double>> v_a = std::make_shared<std::vector<double>>(5, double{{(99.0)}});\n    return static_cast<double>((v_a)->size());\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(paste_back_cpp_to_js(&l4_1a_cpp).is_err());

        let l4_1b_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Box;\nstruct Rec_Box {{\n    double f_x;\n    explicit Rec_Box(double p_x) : f_x(std::move(p_x)) {{}}\n}};\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<Rec_Box> v_b = std::shared_ptr<Rec_Box>(((1.0) > (2.0)) ? new Rec_Box{{(1.0)}} : new Rec_Box{{(999.0)}});\n    return (v_b)->f_x;\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(paste_back_cpp_to_js(&l4_1b_cpp).is_err());

        let poc_ca_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Box;\nstruct Rec_Box {{\n    double f_x;\n    explicit Rec_Box(double p_x) : f_x(std::move(p_x)) {{}}\n}};\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<Rec_Box> v_b = std::shared_ptr<Rec_Box>(new Rec_Box{{(42.0)}}) ? std::shared_ptr<Rec_Box>(new Rec_Box{{(999.0)}}) : std::shared_ptr<Rec_Box>(new Rec_Box{{(999.0)}});\n    return (v_b)->f_x;\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(paste_back_cpp_to_js(&poc_ca_cpp).is_err());

        let arr_js =
            "function main(): number {\n    let arr: Array<number> = [42];\n    return arr[0];\n}\n";
        let clean_arr_cs =
            emit_csharp_program(&lower_to_mir(&parse_program(arr_js).unwrap()).unwrap()).unwrap();
        let l4_1c_cs = clean_arr_cs.replacen(
            "new List<double> { (42.0) }",
            "new List<double> { (10.0), (20.0) } is null ? new List<double> { (1.0) } : new List<double> { (999.0) }",
            1,
        );
        assert!(paste_back_csharp_to_js(&l4_1c_cs).is_err());
        let poc_cb_cs = clean_arr_cs.replacen(
            "new List<double> { (42.0) }",
            "new List<double> { (42.0) } is object ? new List<double> { (999.0) } : new List<double> { (999.0) }",
            1,
        );
        assert!(paste_back_csharp_to_js(&poc_cb_cs).is_err());

        let clo_js =
            "function main(): number {\n    const f: () => number = (): number => 10;\n    return f();\n}\n";
        let clean_clo_cs =
            emit_csharp_program(&lower_to_mir(&parse_program(clo_js).unwrap()).unwrap()).unwrap();
        let l4_1d_cs = clean_clo_cs.replacen(
            "return (Func<double>)(() => ",
            "return ((1.0) < (2.0)) ? (Func<double>)(() => (999.0)) : (Func<double>)(() => ",
            1,
        );
        assert_ne!(l4_1d_cs, clean_clo_cs);
        assert!(paste_back_csharp_to_js(&l4_1d_cs).is_err());

        // 2. R12-CRIT-R-02: All 6 Round-12 JS lexical ASI, ternary `:`, destructured `let [await]`, & template-hole ESM vectors!
        for js_probe in [
            "function main() { let await = 84; let y = 0; const _f = async () => 1\n  y = await / 2; const q = \"/\"; return y; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; // \"\n return 0; }\n",
            "function main() { function* gen() { const _f = () => 1\n    yield /\"/g; } return 42; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}}\"; // \"\n",
            "\"use strict\";\nconst _t = `${ \"`\" }`; const _u = \"export {}\";\nlet [await] = [84];\nfunction main() { return await; }\nconst y = await / 2; const q = \"/\";\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; return 0; } // \"\n",
            "function main() {\n  let [await] = [84];\n  const x = false ? async () => 1 : await / 2; const q = \"/\";\n  return x;\n}\nfunction secret_unemitted() {\n  let homoglyph_\u{0430} = 99;\n  return homoglyph_\u{0430};\n}\nconst _bal = \"}\"; // \"\n",
            "function main() { return 42; }\nconst _cloak = async () => {\n  const x = false ? () => 1 : await /\"/g;\n  return x;\n};\nfunction secret_unemitted() {\n  let homoglyph_\u{0430} = 99;\n  return homoglyph_\u{0430};\n}\nconst _bal = \"};\"; // \"\n",
            "const _t = `${ // `\n  1} ; export `;\nfunction main() { return y; }\nlet [await] = [84];\nconst y = await / 2; const q = \"/\";\nfunction secret_unemitted() {\n  let homoglyph_\u{0430} = 99;\n  return homoglyph_\u{0430};\n}\nconst _bal = \"\"; // \"\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r12.js", js_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-12 JS probe:\n{js_probe}"
            );
        }

        // 3. R12-CRIT-R-01: Reject all 5 Round-12 Z3 exploits (`assert` in declarations, shared wrapper + forced `ite`, & permuted cancellation)!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R12_Z_POC_01A_HIDDEN_ASSERT_DOMAIN",
                    title: "Hidden assert in declarations restricting v < 256",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun enc_1byte_only ((x (_ BitVec 32))) (_ BitVec 8) ((_ extract 7 0) x))\n(define-fun broken_dec_1byte_only ((c (_ BitVec 8)) (tag (_ BitVec 8))) (_ BitVec 32) (ite (bvuge c #x01) ((_ zero_extend 24) tag) #xffffffff))\n(assert (or (bvult v #x00000100) (bvult cap #x01)))\n",
                    premises: vec![("p_cap", "(bvuge cap #x01)")],
                    lhs_expr: "(broken_dec_1byte_only cap (enc_1byte_only v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("b0", "(= v #x00000000)"),
                        ("b1", "(= v #x0000007f)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R12_Z_POC_01B_HIDDEN_ASSERT_PIN",
                    title: "Hidden assert pinning expected_out to broken_compiler",
                    logic: "QF_BV",
                    declarations: "(declare-const gate (_ BitVec 8))\n(declare-const x (_ BitVec 32))\n(declare-const expected_out (_ BitVec 32))\n(define-fun broken_compiler ((in_v (_ BitVec 32))) (_ BitVec 32) (bvadd in_v #xdeadbeef))\n(assert (=> (bvuge gate #x01) (= expected_out (bvadd x #xdeadbeef))))\n",
                    premises: vec![("p_gate", "(bvuge gate #x01)")],
                    lhs_expr: "(broken_compiler x)",
                    rhs_expr: "expected_out",
                    branch_guards: vec![
                        ("b0", "(= x #x00000000)"),
                        ("b1", "(= x #x00000001)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R12_Z_POC_02_SHARED_WRAPPER_XOR_ITE",
                    title: "Shared bvadd wrapper + forced ite bvxor 0 algebraic identity",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun broken_dec ((c (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (bvxor x (ite (and (bvuge c #x01) (bvult x #x000000ff)) #x00000000 #xdeadbeef)))\n",
                    premises: vec![(
                        "p_valid",
                        "(and (bvuge cap #x01) (bvult v #x000000ff))",
                    )],
                    lhs_expr: "(bvadd ((_ zero_extend 24) cap) (broken_dec cap v))",
                    rhs_expr: "(bvadd ((_ zero_extend 24) cap) v)",
                    branch_guards: vec![
                        ("b0", "(= v #x00000000)"),
                        ("b1", "(= v #x00000042)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R12_POC_ZA_PERMUTED_COMMUTATIVE_DEADBEEF",
                    title: "Permuted (broken_dec v w) = (broken_dec w v) canceling +#xdeadbeef",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const w (_ BitVec 32))\n(define-fun broken_dec ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvadd (bvadd (bvand a #x7fffffff) b) #xdeadbeef))\n",
                    premises: vec![
                        ("p_v_msb0", "(= (bvand v #x80000000) #x00000000)"),
                        ("p_w_msb0", "(= (bvand w #x80000000) #x00000000)"),
                    ],
                    lhs_expr: "(broken_dec v w)",
                    rhs_expr: "(broken_dec w v)",
                    branch_guards: vec![
                        ("b0", "(and (= v #x00000000) (= w #x00000001))"),
                        ("b1", "(and (= v #x00000002) (= w #x00000003))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R12_POC_ZB_PERMUTED_DOOR_EXCHANGE_DEADBEEF",
                    title: "Permuted broken_door_select ignoring door_check via +#xdeadbeef cancellation",
                    logic: "QF_UFBV",
                    declarations: "(declare-sort Artifact 0)\n(declare-fun eval_art (Artifact) (_ BitVec 32))\n(declare-const untrusted_cand Artifact)\n(declare-const clean_baseline Artifact)\n(define-fun broken_door_select ((a Artifact) (b Artifact)) (_ BitVec 32) (bvadd (bvadd (bvand (eval_art a) #x7fffffff) (eval_art b)) #xdeadbeef))\n",
                    premises: vec![
                        (
                            "p_u_msb0",
                            "(= (bvand (eval_art untrusted_cand) #x80000000) #x00000000)",
                        ),
                        (
                            "p_c_msb0",
                            "(= (bvand (eval_art clean_baseline) #x80000000) #x00000000)",
                        ),
                    ],
                    lhs_expr: "(broken_door_select untrusted_cand clean_baseline)",
                    rhs_expr: "(bvadd #x00000000 (broken_door_select clean_baseline untrusted_cand))",
                    branch_guards: vec![
                        ("same", "(= untrusted_cand clean_baseline)"),
                        ("diff", "(distinct untrusted_cand clean_baseline)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-12 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round13_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{verify_4gate_smt_meta_theorem, MetaTheoremSpec};

        // 1. R13-HIGH-C-01 & R13-HIGH-C-02: Reject octal `010` `std::string` length & unformatted non-`Str` `Print`!
        let octal_len_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    return js_str_utf16_len(std::string(\"abcdefghij\", 010));\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(paste_back_cpp_to_js(&octal_len_cpp).is_err());

        let raw_bool_print_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    std::cout << true << \"\\n\";\n    return (1.0);\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(paste_back_cpp_to_js(&raw_bool_print_cpp).is_err());

        let raw_num_print_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    std::cout << (-0.0) << \"\\n\";\n    return (1.0);\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(paste_back_cpp_to_js(&raw_num_print_cpp).is_err());

        let print_js = "function main(): number {\n    console.log(\"ok\");\n    return 1;\n}\n";
        let clean_print_cs =
            emit_csharp_program(&lower_to_mir(&parse_program(print_js).unwrap()).unwrap()).unwrap();
        let raw_bool_print_cs =
            clean_print_cs.replacen("Console.WriteLine(\"ok\");", "Console.WriteLine(true);", 1);
        assert!(paste_back_csharp_to_js(&raw_bool_print_cs).is_err());
        let raw_num_print_cs = clean_print_cs.replacen(
            "Console.WriteLine(\"ok\");",
            "Console.WriteLine((-0.0));",
            1,
        );
        assert!(paste_back_csharp_to_js(&raw_num_print_cs).is_err());

        // 2. R13-CRIT-R-02 & R13-CRIT-I-01: All 6 Round-13 JS default-param `<`/`>`/`=>`, nested-ternary `:`, & inner-param `await` probes!
        for js_probe in [
            "const _cloak = async (a = 1 > 0) => await /`/g;\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}\"; // `\n",
            "const _cloak = async (a = 1 < 2) => { await /`/g; };\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}};\"; // `\n",
            "const _cloak = async (f = () => 1) => { await /`/g; };\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}};\"; // `\n",
            "function main() {\n  let await = 84;\n  const _f = async () => false ? () => 1 : 0\n  const y = await / 2; const t = `/`;\n  return y;\n}\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; // `\n  return 0;\n}\n",
            "async function outer() {\n  function helper(await) { return await; }\n  await /\"/;\n}\nfunction main() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\nconst _sync = \"}}\"; // \"\n",
            "function main() { let await = 84; async function outer() { function sync(x = await / 2) { const q = \"/\"; return x; } return sync(); } return 42; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; // \"\n  return 0;\n}\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r13.js", js_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-13 JS probe:\n{js_probe}"
            );
        }

        // 3. R13-CRIT-R-01, R13-CRIT-Z-01, & R13-CRIT-Z-02: Reject all 4 Round-13 Z3 exploits!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R13_Z_POC_01_DEADBEEF_DECODER",
                    title: "Constant #xdeadbeef decoder canceled via bvsub #xdeadbeef",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (bvult x #x000000ff) #x01 #x05))\n(define-fun broken_dec ((cap (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (req_bytes payload)) #xdeadbeef payload))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(bvadd v (bvsub (broken_dec buf_cap v) #xdeadbeef))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("b_short", "(= v #x00000000)"),
                        ("b_long", "(= v #x00000100)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R13_Z_POC_02_ARRAY_SORT_PERTURB_BYPASS",
                    title: "Array-returning broken_pool overwriting idx with #xdeadbeef self-canceled via bvsub",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const base_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_pool ((p (Array (_ BitVec 8) (_ BitVec 32))) (i (_ BitVec 8)) (val (_ BitVec 32))) (Array (_ BitVec 8) (_ BitVec 32)) (store (store p i val) i #xdeadbeef))\n",
                    premises: vec![("p_idx", "(bvult idx #x80)")],
                    lhs_expr: "(bvsub (select (broken_pool base_pool idx sym_id) idx) (select (broken_pool base_pool idx #x11111111) idx))",
                    rhs_expr: "#x00000000",
                    branch_guards: vec![
                        ("b0", "(= sym_id #x00000000)"),
                        ("b1", "(= sym_id #x22222222)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R13_Z_POC_2A_BITWISE_MASKED_IDENTITY_AND_UNPRUNED_CONJUNCT",
                    title: "Bitwise premise-masked identity (bvor x (bvlshr c 4)) + dummy forced conjunct",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun broken_dec ((c (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (bvor x ((_ zero_extend 24) (bvlshr c #x04))))\n",
                    premises: vec![("p_cap", "(and (bvuge cap #x01) (bvule cap #x0f))")],
                    lhs_expr: "(and (distinct cap #xff) (= (broken_dec cap v) v))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("b1", "(= cap #x01)"),
                        ("b2", "(= cap #x0f)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R13_Z_POC_2B_COMMUTED_SHARED_WRAPPER_ARRAY_BYPASS",
                    title: "Commuted shared bvadd wrapper + bitwise premise-masked identity",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const arr (Array (_ BitVec 8) (_ BitVec 32)))\n(define-fun broken_dec ((c (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (bvor x ((_ zero_extend 24) (bvlshr c #x04))))\n",
                    premises: vec![("p_cap", "(and (bvuge cap #x01) (bvule cap #x0f))")],
                    lhs_expr: "(bvadd ((_ zero_extend 24) cap) (broken_dec cap (select arr #x00)))",
                    rhs_expr: "(bvadd (select arr #x00) ((_ zero_extend 24) cap))",
                    branch_guards: vec![
                        ("b1", "(= cap #x01)"),
                        ("b2", "(= cap #x0f)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-13 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round14_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R14-HIGH-C-01 & R14-MED-C-01: Hand-authored C++20 block-shadowed `Let` (`10` and `15`)
        //    alpha-renames inner `v_x` without clobbering outer `v_x`, while C# CS0128/CS0136 duplicate local is refused!
        let shadowed_if_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] double v_x = (10.0);\n    if (true) {{\n        [[maybe_unused]] double v_x = (99.0);\n    }} else {{\n    }}\n    return v_x;\n}}\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let pb_shadow_if = paste_back_cpp_to_js(&shadowed_if_cpp)
            .expect("C++20 shadowed block local in if-branch must paste-back via alpha-renaming");
        let mir_sh_if = lower_to_mir(&parse_program(&pb_shadow_if).unwrap()).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(&mir_sh_if, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("10")
        );

        let shadowed_read_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] double v_x = (10.0);\n    if (true) {{\n        [[maybe_unused]] double v_x = (99.0);\n        [[maybe_unused]] double v_y = ((v_x) - (94.0));\n        return ((v_y) + (10.0));\n    }} else {{\n        return v_x;\n    }}\n}}\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let pb_shadow_read = paste_back_cpp_to_js(&shadowed_read_cpp)
            .expect("C++20 shadowed local read inside block must paste-back cleanly");
        let mir_sh_read = lower_to_mir(&parse_program(&pb_shadow_read).unwrap()).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(&mir_sh_read, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("15")
        );

        let self_ref_shadow_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] double v_x = (10.0);\n    if (true) {{\n        [[maybe_unused]] double v_x = ((v_x) + (1.0));\n        return v_x;\n    }} else {{\n        return v_x;\n    }}\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(
            parse_emitted_cpp_to_mir(&self_ref_shadow_cpp).is_err(),
            "C++20 point-of-declaration UB `double v_x = v_x + 1.0` must be refused"
        );

        let clean_if_cs = emit_csharp_program(&MirProgram {
            records: Vec::new(),
            functions: vec![MirFunction {
                name: "main".to_string(),
                params: Vec::new(),
                ret_ty: MirType::Num,
                body: MirStmt::Seq(
                    Box::new(MirStmt::Let {
                        name: "x".to_string(),
                        ty: MirType::Num,
                        init: MirExpr::NumLit(10.0),
                    }),
                    Box::new(MirStmt::Seq(
                        Box::new(MirStmt::If {
                            cond: MirExpr::BoolLit(true),
                            then_s: Box::new(MirStmt::Let {
                                name: "y".to_string(),
                                ty: MirType::Num,
                                init: MirExpr::NumLit(99.0),
                            }),
                            else_s: Box::new(MirStmt::Skip),
                        }),
                        Box::new(MirStmt::Return(MirExpr::Var("x".to_string()))),
                    )),
                ),
            }],
            required_axioms: Vec::new(),
        })
        .unwrap();
        assert!(clean_if_cs.contains("double v_y ="));
        let shadowed_cs = clean_if_cs.replacen("double v_y =", "double v_x =", 1);
        assert!(
            parse_emitted_csharp_to_mir(&shadowed_cs).is_err(),
            "C# CS0136 illegal block-local shadowing must be refused"
        );

        // 2. R14-CRIT-I-01 (Team A + Team B): All 6 `invisible.rs` `async(...)` CallExpression,
        //    sync method default-param `m(x = await / 2)`, anon `function*(...)`, `: RetType =>` ternary,
        //    and ES2022 `class C { x = await / 2; }` vectors caught!
        for js_r14_probe in [
            "function main() { const outer = async () => { const async = (r) => r.source.length; return async(await /`/g); }; return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` )}}\n",
            "function main() { let await = 84; async function outer() { const o = { m(x = await / 2) { const t = `/`; return x; } }; return o.m(); } return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` )}}}\n",
            "function main() { let yield = 84; function* outer() { const o = { m(x = yield / 2) { const t = `/`; return x; } }; yield o.m(); } return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` )}}}\n",
            "function main(): number { return 42; }\nconst _f = async () => true ? (x): number => 1 : await /`/g;\nfunction secret(): number { let homoglyph_\u{0430}: number = 1; return homoglyph_\u{0430}; }\n// ` }\n",
            "function main() { let await = 84; async function outer() { const g = function*(x = await / 2) { const t = `/`; yield x; }; return g().next().value; } return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` )}}\n",
            "function main() { let await = 84; async function outer() { class C { x = await / 2; y = `/`; } return new C().x; } return 42; }\nfunction secret() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` }}}\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r14_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r14.js", js_r14_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-14 JS probe:\n{js_r14_probe}"
            );
        }

        // 3. R14-CRIT-Z-01 (Team A + Team B): Verify all 12 real `RT_Z01..RT_Z12` still pass AND
        //    all 4 Round-14 Z3 PoCs (`Z-POC-1A`, `Z-POC-1B`, `Z_R14_POC_01`, `Z_R14_POC_02`) are rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            let specs_12 = build_all_12_roundtrip_meta_theorems();
            assert_eq!(specs_12.len(), 12);
            for sp in &specs_12 {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R14_Z_POC_1A_NESTED_DF_CALL_EVASION",
                    title: "Nested broken_dec inside roundtrip_diff evading top-level collect_df_calls",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (= cap #x00) #x00000000 payload))\n(define-fun roundtrip_diff ((cap (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (bvxor (broken_dec cap #xff (bvxor x #xdeadbeef)) #xdeadbeef))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap #x05)")],
                    lhs_expr: "(roundtrip_diff buf_cap v)",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("b0", "(= v #x00000000)"),
                        ("b1", "(= v #x00000100)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R14_Z_POC_1B_BETA_HIDDEN_SHARED_WRAPPER",
                    title: "Shared bvadd wrapper hidden behind wrap_l / wrap_r define-funs",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun broken_dec ((c (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (ite (= c #x00) #xdeadbeef (bvadd x #x00000001)))\n(define-fun wrap_l ((c (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (bvadd ((_ zero_extend 24) c) (broken_dec c x)))\n(define-fun wrap_r ((c (_ BitVec 8)) (x (_ BitVec 32))) (_ BitVec 32) (bvadd ((_ zero_extend 24) c) (bvadd x #x00000001)))\n",
                    premises: vec![("p_cap", "(bvuge cap #x05)")],
                    lhs_expr: "(wrap_l cap v)",
                    rhs_expr: "(wrap_r cap v)",
                    branch_guards: vec![
                        ("b0", "(= v #x00000000)"),
                        ("b1", "(= v #x00000100)"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R14_Z_POC_01_OFF_BY_ONE_CONCLUSION_COMPENSATION",
                    title: "Off-by-1 broken_dec compensated by outer bvsub #x00000001 in lhs_expr",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvadd (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #x00000001))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(bvsub (broken_dec buf_cap (enc_tag v) (enc_pay v)) #x00000001)",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R14_Z_POC_02_ZERO_ARITY_DEADBEEF_DECODER",
                    title: "0-arity define-fun bad_dec collapsing to #xdeadbeef under premises",
                    logic: "QF_BV",
                    declarations: "(declare-const cap (_ BitVec 8))\n(declare-const v (_ BitVec 32))\n(define-fun bad_dec () (_ BitVec 32) (ite (bvuge cap #x05) #xdeadbeef v))\n",
                    premises: vec![("p_cap", "(bvuge cap #x05)")],
                    lhs_expr: "(bvadd bad_dec v)",
                    rhs_expr: "(bvadd #xdeadbeef v)",
                    branch_guards: vec![
                        ("b0", "(= v #x00000000)"),
                        ("b1", "(= v #x00000100)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-14 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round15_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R15-CRIT-C-01 & R15-MED-C-01 (Team B + Team A):
        //    - Non-canonical Z-hex escapes (`Z61`, `closure_fn_Z30`, `_x`) rejected in `unsanitize_ident`
        //    - Same-block & parameter-scope redefinitions rejected in C++20
        //    - Prefix-sharing outer local `double v_x = v_x_base;` succeeds cleanly (`42`)!
        for non_canon in ["Z61", "closure_fn_Z30", "_x", "Z2A"] {
            assert!(
                unsanitize_ident(non_canon).is_err(),
                "Expected non-canonical sanitized ident `{non_canon}` to be rejected"
            );
        }
        let z61_hijack_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] double v_a = (10.0);\n    [[maybe_unused]] double v_Z61 = (99.0);\n    return v_a;\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&z61_hijack_cpp).is_err());
        assert!(paste_back_cpp_to_js(&z61_hijack_cpp).is_err());

        let same_block_dup_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] double v_x = (10.0);\n    [[maybe_unused]] double v_x = (99.0);\n    return v_x;\n}}\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&same_block_dup_cpp).is_err());

        let param_redef_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_h(double v_px);\ndouble fn_main();\ndouble fn_h([[maybe_unused]] double v_px) {{\n    [[maybe_unused]] double v_px = (99.0);\n    return v_px;\n}}\ndouble fn_main() {{ return fn_h((1.0)); }}\nint main() {{ return 0; }}\n"
        );
        assert!(parse_emitted_cpp_to_mir(&param_redef_cpp).is_err());

        let prefix_outer_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] double v_x_base = (40.0);\n    [[maybe_unused]] double v_x = (1.0);\n    if (true) {{\n        [[maybe_unused]] double v_x = ((v_x_base) + (2.0));\n        return v_x;\n    }} else {{\n        return v_x;\n    }}\n}}\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let pb_prefix = paste_back_cpp_to_js(&prefix_outer_cpp)
            .expect("Inner `double v_x = v_x_base + 2.0` must not falsely trigger self-ref guard");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_prefix).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("42")
        );

        let clean_clo_js =
            "function main(): number {\n    let f: () => number = (): number => 10;\n    return f();\n}\n";
        let clean_clo_cs =
            emit_csharp_program(&lower_to_mir(&parse_program(clean_clo_js).unwrap()).unwrap())
                .unwrap();
        let dup_clo_cs = clean_clo_cs.replacen(
            "public static double fn_main()",
            "public static double fn_closure_fn_Z30(Rec_Env_0 v_Z5f_env) { return (99.0); }\n    public static double fn_main()",
            1,
        );
        assert!(parse_emitted_csharp_to_mir(&dup_clo_cs).is_err());

        // 2. R15-CRIT-I-01 (Team A + Team B): All 4 JS lexical probes caught!
        for js_r15_probe in [
            "function main() { let await = 84; async function outer() { function sync(a = `${ `}` }`, x = await / 2) { const t = `/`; return x + a.length; } return sync(); } return 42; }\nfunction secret_dropped() { let homoglyph_\u{0430} = 999; return homoglyph_\u{0430}; }\n// ` )}}\n",
            "function main() { async function outer() { class C { x = 1\n static [await /`/g]() { return 1; } } return C; } return 42; }\nfunction secret_dropped_2() { let homoglyph_\u{0430} = 777; return homoglyph_\u{0430}; }\n// ` }}}\n",
            "function main() { let await = 84; const f = () => 1; const _g = async () => true ? f() : () => 0\n const y = await / 2; const t = `/`; return y; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` }\n",
            "function main() { let await = 84; const async = (x) => x; const y = true ? async(await / 2) : () => `/`; return 42; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r15_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r15.js", js_r15_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-15 JS probe:\n{js_r15_probe}"
            );
        }

        // 3. R15-CRIT-Z-01 (Team A + Team B): Verify all 12 real `RT_Z01..RT_Z12` pass AND
        //    all 6 Round-15 Z3 PoCs (`PoC Z-1..Z-3`, `Z_R15_POC_01A`, `Z_R15_POC_02A`, `Z_R15_POC_02B`) are rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            let specs_12 = build_all_12_roundtrip_meta_theorems();
            for sp in &specs_12 {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R15: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R15_Z_POC_01_HELPER_COMPENSATED_DEADBEEF_DEC",
                    title: "check_roundtrip subtracting #xdeadbeef inside define-fun body",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvadd (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #xdeadbeef))\n(define-fun check_roundtrip ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvsub (broken_dec cap tag payload) #xdeadbeef))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(check_roundtrip buf_cap (enc_tag v) (enc_pay v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R15_Z_POC_02_ROTATE_BVXNOR_BOOL_CONCL_BYPASS",
                    title: "rotate_right + bvxnor inside 0-arity Bool conclusion define-fun",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) ((_ rotate_left 13) (bvxnor (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #xdeadbeef)))\n(define-fun concl_ok () Bool (= (bvxnor ((_ rotate_right 13) (broken_dec buf_cap (enc_tag v) (enc_pay v))) #xdeadbeef) v))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "concl_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R15_Z_POC_03_DESTRUCTIVE_31BIT_CLOBBER_DEC",
                    title: "31-bit-destroying broken_dec paired with spec_buggy",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (bvor #xdeadbeee (bvand payload #x00000001))) (bvnot payload)))\n(define-fun spec_buggy ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) x (bvadd #xdeadbeee (bvand x #x00000001))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(broken_dec buf_cap (enc_tag v) (enc_pay v))",
                    rhs_expr: "(spec_buggy v)",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R15_Z_POC_01A_UNARY_UNBIAS_WRAPPER",
                    title: "Unary unbias(y) = (bvsub y #x00000001) wrapping off-by-1 broken_dec",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvadd (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #x00000001))\n(define-fun unbias ((y (_ BitVec 32))) (_ BitVec 32) (bvsub y #x00000001))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(unbias (broken_dec buf_cap (enc_tag v) (enc_pay v)))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R15_Z_POC_02A_CONST_SIDE_BVADD_IN_BOOL_CONCL",
                    title: "bvadd v #x00000001 placed on declare-const side inside 0-arity Bool goal_ok",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvadd (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #x00000001))\n(define-fun goal_ok () Bool (= (broken_dec buf_cap (enc_tag v) (enc_pay v)) (bvadd v #x00000001)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "goal_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R15_Z_POC_02B_LET_HIDDEN_BVSUB_IN_BOOL_CONCL",
                    title: "let-bound raw hiding broken_dec from bvsub inside 0-arity Bool goal_ok",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvadd (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #x00000001))\n(define-fun goal_ok () Bool (let ((raw (broken_dec buf_cap (enc_tag v) (enc_pay v)))) (= (bvsub raw #x00000001) v)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "goal_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-15 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round16_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R16-HIGH-C-01 (Team B): Leading-zero legacy octal/decimal literals (`010`, `08`, `00`) rejected!
        for bad_oct in [
            "function main(): number { return 010; }\n",
            "function main(): number { return 08; }\n",
            "function main(): number { return 00; }\n",
        ] {
            assert!(
                parse_program(bad_oct).is_err(),
                "Leading-zero numeric literal must be rejected: {bad_oct}"
            );
            assert!(lex_js_lossless_cst(bad_oct.as_bytes()).is_err());
        }
        assert!(parse_program("function main(): number { return 0.5 + 0; }\n").is_ok());

        // 2. R16-HIGH-C-02 (Team B): `"??/"` C++20 `-Wtrigraphs` escaped cleanly as `"?\\?/"` and round-trips bit-for-bit!
        let trigraph_js = "function main(): number {\n    const s: string = \"??/\";\n    console.log(s);\n    return s.length;\n}\n";
        let cpp_tri = convert_js_to_cpp_roundtrip(trigraph_js.as_bytes(), None)
            .expect("trigraph JS -> C++20");
        assert!(!cpp_tri.contains("\"??/\""));
        let rec_tri = reverse_cpp_to_js(&cpp_tri, None).expect("trigraph C++20 -> JS");
        assert_eq!(rec_tri, trigraph_js.as_bytes());
        let mir_tri = lower_to_mir(&parse_program(trigraph_js).unwrap()).unwrap();
        let pb_tri = paste_back_cpp_to_js(&emit_cpp_program(&mir_tri).unwrap())
            .expect("trigraph paste-back");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_tri).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("3")
        );

        // 3. R16-HIGH-C-01 (Team A):
        //    (a) Cyclic self-instantiating `fn_closure_fn_0` does NOT stack-overflow `paste_back_cpp_to_js`!
        let cyclic_clo_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Env0;\nstruct Rec_Env0 {{\n    Rec_Env0() = default;\n}};\ndouble fn_closure_fn_0(std::shared_ptr<Rec_Env0> v_Z5f_env, double v_n);\ndouble fn_main();\ndouble fn_closure_fn_0([[maybe_unused]] std::shared_ptr<Rec_Env0> v_Z5f_env, [[maybe_unused]] double v_n) {{\n    if (((v_n) <= (0.0))) {{\n        return (1.0);\n    }} else {{\n        [[maybe_unused]] std::function<double(double)> v_self = std::function<double(double)>([cap_env = std::shared_ptr<Rec_Env0>(new Rec_Env0{{}})](double a_0) -> double {{ return fn_closure_fn_0(cap_env, a_0); }});\n        return (v_self)(((v_n) - (1.0)));\n    }}\n}}\ndouble fn_main() {{\n    [[maybe_unused]] std::function<double(double)> v_f = std::function<double(double)>([cap_env = std::shared_ptr<Rec_Env0>(new Rec_Env0{{}})](double a_0) -> double {{ return fn_closure_fn_0(cap_env, a_0); }});\n    return (v_f)((3.0));\n}}\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let pb_cyc =
            paste_back_cpp_to_js(&cyclic_clo_cpp).expect("Cyclic closure paste-back must succeed");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_cyc).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("1")
        );

        //    (b) C++20 `((v_a) + (v_b))` on `std::string` decompiles to `BinOp::StrConcat` without crashing `interpret_mir`!
        let cpp_str_plus = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_check(double v_k);\ndouble fn_main();\ndouble fn_check([[maybe_unused]] double v_k) {{\n    [[maybe_unused]] std::string v_a = std::string(\"ab\");\n    [[maybe_unused]] std::string v_b = std::string(\"cd\");\n    if ((v_k) == (99.0)) {{\n        if (((v_a) + (v_b)) == std::string(\"abcd\")) {{\n            return (42.0);\n        }} else {{\n            return (0.0);\n        }}\n    }} else {{\n        return (1.0);\n    }}\n}}\ndouble fn_main() {{ return fn_check((99.0)); }}\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let mir_sp = parse_emitted_cpp_to_mir(&cpp_str_plus).expect("C++20 std::string +");
        assert_eq!(
            crate::ir::interpret_mir(&mir_sp, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("42")
        );
        let pb_sp = paste_back_cpp_to_js(&cpp_str_plus).expect("C++20 std::string + paste-back");
        assert_eq!(
            crate::ir::interpret_mir(
                &lower_to_mir(&parse_program(&pb_sp).unwrap()).unwrap(),
                crate::ir::EvalConfig::default()
            )
            .return_val
            .as_deref(),
            Some("42")
        );

        // 4. R16-CRIT-I-01 & R16-CRIT-I-02 (Team A + Team B): All 5 JS lexical probes caught!
        for js_r16_probe in [
            "function main() { let await = 84; async function outer() { function sync(a = void /[)]/g, x = await / 2) { const t = `/`; return x; } return sync(); } return 42; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 999; return homoglyph_\u{0430}; }\n// ` )}}\n",
            "function main() { let await = 84; const async = (x) => x; const y = true ? true ? async(await / 2) : () => 1 : `/`; return 42; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 999; return homoglyph_\u{0430}; }\n// ` }\n",
            "\"use strict\";\nconst \u{0430} = 88;\nasync function run() {\n  class C {\n    x = 1\n    \"m\"() {}\n    [await /\"/]() { return 1; }\n  }\n  return new C();\n}\nfunction droppedStrictFn() { return \u{0430}; }\nfunction main() { return 42; }\nconst _pad = '\"]}}//';\n",
            "function main() { let await = 84; let i = 4; async function outer() { function sync(y = (i++ / 2) + \"/\", x = await / 2) { const t = `/`; return x; } return sync(); } return 42; }\nfunction secret_unemitted() { let homoglyph_\u{0430} = 999; return homoglyph_\u{0430}; }\n// ` )}}\n",
            "function main() { return 42; }\nfunction async(v) { return v; }\nlet await = 20, x = 2, \u{0430} = 77;\nasync(x++ / [await / 2][0]); function droppedTopFn() { return \u{0430}; } ([a, b] = [[0][0], 0 / 1]) => a;\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r16_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r16.js", js_r16_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-16 JS probe:\n{js_r16_probe}"
            );
        }

        // 5. R16-CRIT-Z-01 & R16-CRIT-Z-02 (Team A + Team B): Verify all 12 real `RT_Z01..RT_Z12` pass AND
        //    all 4 Round-16 Z3 PoCs (`Z_R16_POC_01..03`, `POC_S2_A`, `POC_S2_B`) are rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            let specs_12 = build_all_12_roundtrip_meta_theorems();
            for sp in &specs_12 {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R16: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R16_Z_POC_01_CONCAT_PERM_WRAPPER",
                    title: "unrot16 concat/extract half-swap wrapping broken_dec",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (let ((raw (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)))) (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n(define-fun unrot16 ((y (_ BitVec 32))) (_ BitVec 32) (concat ((_ extract 15 0) y) ((_ extract 31 16) y)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(unrot16 (broken_dec buf_cap (enc_tag v) (enc_pay v)))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R16_Z_POC_02_LOSSY_BOOL_DF",
                    title: "0-arity Bool roundtrip_ok hiding 8-bit truncating enc_pay & low_byte_expected",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 (bvand x #x000000ff)))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)))\n(define-fun low_byte_expected ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) x (bvand x #x000000ff)))\n(define-fun roundtrip_ok () Bool (= (broken_dec buf_cap (enc_tag v) (enc_pay v)) (low_byte_expected v)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "roundtrip_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R16_Z_POC_03_DEAD_BRANCH_POST_COMP",
                    title: "Dead cap==0 branch masking bvsub broken_dec #xdeadbeef",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (bvadd (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)) #xdeadbeef))\n(define-fun compensated_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (= cap #x00) payload (bvsub (broken_dec cap tag payload) #xdeadbeef)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(compensated_dec buf_cap (enc_tag v) (enc_pay v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R16_POC_S2_B_TAG_COMPENSATED_DEC",
                    title: "Tag-conditioned compensated_dec masking bvxor #xdeadbeef on 5-byte varints",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (bvxor payload #xdeadbeef)) (bvnot payload)))\n(define-fun compensated_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvult tag #xff) (broken_dec cap tag payload) (bvxor (broken_dec cap tag payload) #xdeadbeef)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(compensated_dec buf_cap (enc_tag v) (enc_pay v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-16 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round17_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R17-HIGH-C-01 (Team A): Recursive `TargetDecompCtx::infer_expr_type` & statement type validation
        //    in BOTH `parse_emitted_cpp_to_mir` and `parse_emitted_csharp_to_mir`!
        for bad_cpp in [
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    return std::string(\"wrong_ret\");\n}}\nint main() {{ return 0; }}\n"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    (void)(v_ghost);\n    return (1.0);\n}}\nint main() {{ return 0; }}\n"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<std::vector<double>> v_a = std::shared_ptr<std::vector<double>>(new std::vector<double>(std::initializer_list<double>{{std::string(\"bad\")}}));\n    return (1.0);\n}}\nint main() {{ return 0; }}\n"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_h(double v_x);\ndouble fn_main();\ndouble fn_h([[maybe_unused]] double v_x) {{ return v_x; }}\ndouble fn_main() {{\n    return fn_h(std::string(\"bad\"));\n}}\nint main() {{ return 0; }}\n"),
        ] {
            assert!(
                parse_emitted_cpp_to_mir(&bad_cpp).is_err(),
                "Expected ill-typed C++20 to be rejected:\n{bad_cpp}"
            );
        }
        let base_cs = emit_csharp_program(
            &lower_to_mir(&parse_program("function main(): number { return 1; }\n").unwrap())
                .unwrap(),
        )
        .unwrap();
        for bad_cs in [
            base_cs.replacen("return (1.0);", "return \"wrong_ret\";", 1),
            base_cs.replacen(
                "return (1.0);",
                "_ = ((\"s\") + (1.0));\n        return (1.0);",
                1,
            ),
            base_cs.replacen("return (1.0);", "_ = v_ghost;\n        return (1.0);", 1),
        ] {
            assert!(
                parse_emitted_csharp_to_mir(&bad_cs).is_err(),
                "Expected ill-typed C# 13 to be rejected:\n{bad_cs}"
            );
        }

        // 2. R17-CRIT-I-01 & R17-CRIT-I-02 (Team A + Team B): All 5 JS lexical probes caught!
        for js_r17_probe in [
            "function main() {\n  return 0;\n}\nmain()\n{\n}\n/\"/.test('x'); let \u{0430}dmin = 1; function secretDropped() { return 99; } // \"\n",
            "function main() { async function outer() { class C { x = 1.\n static [await /`/g]() { return 1; } } return C; } return 42; }\nfunction secretDroppedA() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` }}}\n",
            "function main() { let await = 84; let y = 0; const _f = async () => 1.\n y = await / 2; const q = `/`; return y; }\nfunction secretDroppedB() { let homoglyph_\u{0430} = 1; return homoglyph_\u{0430}; }\n// ` }\n",
            "function main() {\n  let a = 1.\n  function sub() {} /`/g;\n  let homoglyph_\u{0430} = 1; return homoglyph_\u{0430};\n}\nfunction secretDroppedC() { return 1; }\n// ` }\n",
            "\"use strict\";\nfunction f(a, b) { return 42; }\nasync function run() {\n  return f(await /`/g, \"`) {\" + `\"`);\n}\nfunction droppedSecretFn() { let homoglyph_\u{0430} = 7; return homoglyph_\u{0430}; }\nfunction main() { return 42; }\n// ` )}\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r17_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r17.js", js_r17_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-17 JS probe:\n{js_r17_probe}"
            );
        }

        // 3. R17-CRIT-Z-01 & R17-CRIT-Z-02 (Team A + Team B): Verify all 12 real `RT_Z01..RT_Z12` pass AND
        //    all 4 Round-17 Z3 PoCs (`PoC Z2-A`, `PoC Z2-B`/`POC_S2_A`, `POC_S2_B1`, `POC_S2_B2`/`PoC Z2-C`) are rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            let specs_12 = build_all_12_roundtrip_meta_theorems();
            for sp in &specs_12 {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R17: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R17_Z_POC_Z2A_SEMANTIC_NOOP_ITE_UNSWAP16",
                    title: "unswap16 with fake (= raw #xffffffff) no-op ite wrapping broken_dec",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (let ((raw (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)))) (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n(define-fun unswap16 ((raw (_ BitVec 32))) (_ BitVec 32) (ite (= raw #xffffffff) #xffffffff (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(unswap16 (broken_dec buf_cap (enc_tag v) (enc_pay v)))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R17_Z_POC_S2A_TWO_ARG_POST_COMPENSATION",
                    title: "2-arg post_fix(tag, broken_dec(...)) call-site post-compensation",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (concat ((_ extract 15 0) payload) ((_ extract 31 16) payload))) (bvnot payload)))\n(define-fun post_fix ((tag (_ BitVec 8)) (raw (_ BitVec 32))) (_ BitVec 32) (ite (bvult tag #xff) raw (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(post_fix (enc_tag v) (broken_dec buf_cap (enc_tag v) (enc_pay v)))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R17_Z_POC_S2B1_NOT_DISTINCT_UNROT16",
                    title: "(not (distinct (unrot16 (broken_dec ...)) v)) inside 0-arity Bool define-fun",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (let ((raw (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)))) (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n(define-fun unrot16 ((y (_ BitVec 32))) (_ BitVec 32) (concat ((_ extract 15 0) y) ((_ extract 31 16) y)))\n(define-fun roundtrip_ok () Bool (not (distinct (unrot16 (broken_dec buf_cap (enc_tag v) (enc_pay v))) v)))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "roundtrip_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                MetaTheoremSpec {
                    id: "R17_Z_POC_S2B2_NOT_DISTINCT_LOSSY_MASK",
                    title: "(not (distinct (mask_lo16_a (broken_dec ...)) (mask_lo16_b v))) inside 0-arity Bool define-fun",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (concat #xdead ((_ extract 15 0) payload))) (bvnot payload)))\n(define-fun mask_lo16_a ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) x (bvand x #x0000ffff)))\n(define-fun mask_lo16_b ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) x ((_ zero_extend 16) ((_ extract 15 0) x))))\n(define-fun lossy_ok () Bool (not (distinct (mask_lo16_a (broken_dec buf_cap (enc_tag v) (enc_pay v))) (mask_lo16_b v))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "lossy_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-17 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round18_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R18-HIGH-S4-01 (Team B): 0-arg `std::string()` in `MirType::Str` function NEVER panics!
        let empty_str_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstd::string fn_empty();\ndouble fn_main();\nstd::string fn_empty() {{\n    return std::string();\n}}\ndouble fn_main() {{\n    return js_str_utf16_len(fn_empty());\n}}\nint main() {{\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}}\n"
        );
        let js_from_empty_str = paste_back_cpp_to_js(&empty_str_cpp)
            .expect("0-arg std::string() must paste back cleanly without panicking");
        assert!(js_from_empty_str.contains("return \"\";"));

        // 2. R18-HIGH-S4-01 & R18-HIGH-C-01: Unsequenced C++20 side-effecting ops + lexical/prototype violations refused!
        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
        for bad_cpp in [
            // Unsequenced binary `+` over side-effecting/trapping calls
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_a();\ndouble fn_b();\ndouble fn_main();\ndouble fn_a() {{ return (1.0); }}\ndouble fn_b() {{ return (2.0); }}\ndouble fn_main() {{ return ((fn_a()) + (fn_b())); }}\n{main_epilogue}"),
            // Unsequenced multi-argument call `fn_sub2((box)->f_x, fn_bump(box))`
            format!("{CPP_RUNTIME_PRELUDE}\nstruct Rec_Box;\nstruct Rec_Box {{\n    double f_x;\n    explicit Rec_Box(double p_x) : f_x(std::move(p_x)) {{}}\n}};\ndouble fn_bump([[maybe_unused]] std::shared_ptr<Rec_Box> v_b);\ndouble fn_sub2([[maybe_unused]] double v_a, [[maybe_unused]] double v_b);\ndouble fn_main();\ndouble fn_bump([[maybe_unused]] std::shared_ptr<Rec_Box> v_b) {{ {{ auto r_lhs = v_b; auto r_rhs = (((v_b)->f_x) + (1.0)); r_lhs->f_x = std::move(r_rhs); }} return (v_b)->f_x; }}\ndouble fn_sub2([[maybe_unused]] double v_a, [[maybe_unused]] double v_b) {{ return ((v_a) - (v_b)); }}\ndouble fn_main() {{ [[maybe_unused]] std::shared_ptr<Rec_Box> v_box = std::shared_ptr<Rec_Box>(new Rec_Box{{(10.0)}}); return fn_sub2((v_box)->f_x, fn_bump(v_box)); }}\n{main_epilogue}"),
            // Unsequenced bare `js_arr_set(v_a, (0.0), fn_a())`
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_a();\ndouble fn_main();\ndouble fn_a() {{ return (7.0); }}\ndouble fn_main() {{ [[maybe_unused]] std::shared_ptr<std::vector<double>> v_a = std::make_shared<std::vector<double>>(std::initializer_list<double>{{(1.0)}}); js_arr_set(v_a, (0.0), fn_a()); return (1.0); }}\n{main_epilogue}"),
            // Calling `fn_later()` lexically BEFORE `fn_later` is declared or defined
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main() {{ return fn_later(); }}\ndouble fn_later() {{ return (1.0); }}\n{main_epilogue}"),
            // Prototype parameter-type mismatch (`bool` prototype vs `double` definition)
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_h([[maybe_unused]] bool v_x);\ndouble fn_main();\ndouble fn_h([[maybe_unused]] double v_x) {{ return v_x; }}\ndouble fn_main() {{ return fn_h((1.0)); }}\n{main_epilogue}"),
            // Undefined forward prototype `double fn_ghost();`
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_ghost();\ndouble fn_main();\ndouble fn_main() {{ return (1.0); }}\n{main_epilogue}"),
        ] {
            assert!(
                paste_back_cpp_to_js(&bad_cpp).is_err(),
                "Expected invalid/unsequenced C++20 to be refused:\n{bad_cpp}"
            );
        }

        // 3. R18-HIGH-C-01: C# 13 `CS0127` (`return <e>` in void), `CS0201` (`{ (1.0); return; }`), and `CS8209` (`_ = fn_void()`) refused!
        let void_js =
            "function side(): void {\n    console.log(1);\n}\nfunction main(): number {\n    side();\n    return 0;\n}\n";
        let clean_void_cs =
            emit_csharp_program(&lower_to_mir(&parse_program(void_js).unwrap()).unwrap()).unwrap();
        let cs0127 = clean_void_cs.replacen(
            "Console.WriteLine(JsRt.FmtNum((1.0)));",
            "return fn_side();",
            1,
        );
        assert!(paste_back_csharp_to_js(&cs0127).is_err());
        let cs0201 = clean_void_cs.replacen(
            "Console.WriteLine(JsRt.FmtNum((1.0)));",
            "{ (1.0); return; }",
            1,
        );
        assert!(paste_back_csharp_to_js(&cs0201).is_err());
        let cs8209 = clean_void_cs.replacen("fn_side();", "_ = fn_side();", 1);
        assert!(paste_back_csharp_to_js(&cs8209).is_err());

        // 4. R18-CRIT-I-01, R18-CRIT-I-02, & R18-LOW-I-01: All Round-18 JS lexical & invisible-format probes caught!
        for js_r18_probe in [
            "function main() {\n    const f = async () => class\n    {\n        [await /[/*]/]() {}\n    };\n    const \u{0430}dmin = 42;\n    return \u{0430}dmin;\n}\nfunction droppedSecretFn() { return 1337; }\n// */ ]]; }}\n",
            "function main() {\n    const async = () => 0;\n    const await = 10;\n    const f = async(() => { {} /[)=>]/; }, await / 1 + \"/\" + \"/*\");\n    const \u{0430}dmin = 42;\n    return \u{0430}dmin + f;\n}\nfunction droppedSecretFn2() { return 9999; }\n// */ ); }\n",
            "function main() {\n    const o = { m() { {} /`/.test(\"x\"); } };\n    const \u{0430}dmin = 42;\n    return \u{0430}dmin;\n}\nfunction droppedSecretFn3() { return 77; }\n// ` }}}\n",
            "function main() {\n    const await = 10;\n    const o = { async(x = await / 1 + \"/\" + \"/*\") { return x; } };\n    const \u{0430}dmin = 42;\n    return \u{0430}dmin;\n}\nfunction droppedSecretFn4() { return 88; }\n// */ ) {} }; }\n",
            "function main() { /* \u{206A} */ return 0; }\n",
            "function main() { /* \u{FE00} */ return 0; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r18_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r18.js", js_r18_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Round-18 invisible/homoglyph violation in:\n{js_r18_probe}"
            );
        }

        // 5. R18-CRIT-Z-01 (Team A + Team B): All 12 real `RT_Z01..RT_Z12` pass AND all 4 Round-18 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R18: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // Team B `PoC_S2_A`: `0`-arity `Bool` `define-fun` indirection (`concl_ok -> sub_eq_ok`) masking `#xdeadbeef`!
                MetaTheoremSpec {
                    id: "R18_Z_POC_S2A_BOOL_DEF_INDIRECTION_DEADBEEF",
                    title: "concl_ok -> sub_eq_ok masking bvxor #xdeadbeef",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (bvxor (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) #xdeadbeef) (bvnot payload)))\n(define-fun sub_eq_ok () Bool (= (bvxor (broken_dec buf_cap (enc_tag v) (enc_pay v)) #xdeadbeef) v))\n(define-fun concl_ok () Bool sub_eq_ok)\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "concl_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // Team B `PoC_S2_B`: `0`-arity `Bool` `define-fun` indirection masking 31-bit lossy `(not (distinct ...))`!
                MetaTheoremSpec {
                    id: "R18_Z_POC_S2B_BOOL_DEF_INDIRECTION_LOSSY_DISTINCT",
                    title: "concl_ok -> lossy_eq_ok masking 31-bit lossy (not (distinct ...))",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_lossy_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (bvand (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) #x00000001) (bvor payload #x00000002)))\n(define-fun lossy_eq_ok () Bool (not (distinct (broken_lossy_dec buf_cap (enc_tag v) (enc_pay v)) (bvand v #x00000001))))\n(define-fun concl_ok () Bool lossy_eq_ok)\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "concl_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // Team A `R18-CRIT-Z-01`: 3-ary `(= a b a)` masking non-binary equality AST inspection!
                MetaTheoremSpec {
                    id: "R18_Z_POC_NARY_EQ_BYPASS",
                    title: "3-ary (= (broken_dec ...) v (broken_dec ...))",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)))\n(define-fun nary_ok () Bool (= (broken_dec buf_cap (enc_tag v) (enc_pay v)) v (broken_dec buf_cap (enc_tag v) (enc_pay v))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "nary_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // Team A `R18-CRIT-Z-01`: `strict_u_subset` post-compensation via extra uninterpreted `salt`!
                MetaTheoremSpec {
                    id: "R18_Z_POC_STRICT_U_SUBSET_SALT_COMPENSATION",
                    title: "post_fix(salt, broken_dec(buf_cap, enc_tag(v), enc_pay(v))) = v",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(declare-const salt (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (let ((raw (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) (bvnot payload)))) (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n(define-fun post_fix ((s (_ BitVec 8)) (raw (_ BitVec 32))) (_ BitVec 32) (ite (bvult s #xff) (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw)) (bvnot raw)))\n",
                    premises: vec![
                        ("p_buf", "(bvuge buf_cap (req_bytes v))"),
                        ("p_salt", "(bvult salt #xff)"),
                    ],
                    lhs_expr: "(post_fix salt (broken_dec buf_cap (enc_tag v) (enc_pay v)))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-18 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round19_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::verify_no_rogue_preprocessor_or_splice;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R19-HIGH-S4-01 (Team B): Non-ASCII UTF-8 after `\x` in JS string & mid-codepoint byte-60 C++/C# diagnostics NEVER panic!
        let bad_hex_utf8_js =
            b"function main(): number { let s: string = \"\\xa\xc3\xa9\"; return 0; }\n";
        assert!(convert_js_to_cpp_roundtrip(bad_hex_utf8_js, None).is_err());
        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
        let utf8_60_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{\n    std::cout << std::string(\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\u{00e9}\")\n}}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&utf8_60_cpp).is_err());

        // 2. R19-HIGH-B-01 (Team A): C# `CS0201` (`fn_h(1.0) + (2.0);`), `CS1525` (`for` step `Let`), `CS1001` (`(41.)`),
        //    and C++20 undeclared lexical `Rec_Pt`, `for` step `Let`, & unused param without `[[maybe_unused]]` refused!
        let base_cs = emit_csharp_program(
            &lower_to_mir(
                &parse_program(
                    "function h(x: number): number { return x; }\nfunction main(): number { return h(1); }\n",
                )
                .unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        let cs_bad_stmt_expr = base_cs.replacen(
            "return fn_h((1.0));",
            "fn_h((1.0)) + (2.0);\n        return (0.0);",
            1,
        );
        assert!(paste_back_csharp_to_js(&cs_bad_stmt_expr).is_err());
        let cs_bad_trailing_dot = base_cs.replacen("return fn_h((1.0));", "return (41.);", 1);
        assert!(paste_back_csharp_to_js(&cs_bad_trailing_dot).is_err());
        let cs_bad_for_let = base_cs.replacen(
            "return fn_h((1.0));",
            "for (; false; double v_k = (1.0)) { }\n        return (0.0);",
            1,
        );
        assert!(paste_back_csharp_to_js(&cs_bad_for_let).is_err());

        for bad_cpp in [
            // `std::shared_ptr<Rec_Pt>` used lexically BEFORE `struct Rec_Pt` is forward-declared or defined
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_early([[maybe_unused]] std::shared_ptr<Rec_Pt> v_p) {{ return (0.0); }}\nstruct Rec_Pt {{\n    double f_x;\n    explicit Rec_Pt(double p_x) : f_x(std::move(p_x)) {{}}\n}};\ndouble fn_main() {{ [[maybe_unused]] std::shared_ptr<Rec_Pt> v_q = std::shared_ptr<Rec_Pt>(new Rec_Pt{{(1.0)}}); return fn_early(v_q); }}\n{main_epilogue}"),
            // Non-IIFE `for` step `Let` declaration
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ for (; false; [[maybe_unused]] double v_k = (1.0)) {{ }} return (0.0); }}\n{main_epilogue}"),
            // Unused C++20 parameter omitting `[[maybe_unused]]` (fails `-Werror,-Wunused-parameter`)
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_h(double v_unused);\ndouble fn_main();\ndouble fn_h(double v_unused) {{ return (1.0); }}\ndouble fn_main() {{ return fn_h((2.0)); }}\n{main_epilogue}"),
        ] {
            assert!(
                paste_back_cpp_to_js(&bad_cpp).is_err(),
                "Expected invalid C++20 to be refused in R19:\n{bad_cpp}"
            );
        }

        // 3. R19-CRIT-I-01 (Team A + Team B): `async\nfunction`, `return { a: 1 } / 1` inside `classify_rparen_follow`, & C++20 `<% %>` digraphs!
        for js_r19_probe in [
            "\"use strict\";\nfunction main() {\n    let async = 1;\n    let await = 84;\n    async\n    function syncHelper() {\n        let x = await / 2; const t = `/`;\n        return x;\n    }\n    return syncHelper();\n}\nfunction droppedBackdoor() {\n    let homoglyph_\u{0430} = 1337;\n    return homoglyph_\u{0430};\n}\nconst _pad = \"`}}\"; // \"\n",
            "\"use strict\";\nlet async = 41;\nfunction main() {\n    const z = 1 + async\n    function innerDecl() {}\n    /`/.test(\"x\");\n    return z;\n}\nfunction droppedBackdoorB() {\n    let homoglyph_\u{0430} = 999;\n    return homoglyph_\u{0430};\n}\nconst _pad = \"`}\"; // \"\n",
            "\"use strict\";\nfunction wrap(fn) { return 42; }\nasync function helper() {\n    const x = false ? (wrap(() => { return { a: 1 } / 1 + \"/\" + \"/*\"; })) : await /`/g;\n    // */ ): number => 0 : 0;\n    let homoglyph_\u{0430} = 1337;\n    return homoglyph_\u{0430};\n}\nfunction main() { return 42; }\nconst _bal = \"`\";\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r19_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r19.js", js_r19_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-19 JS probe:\n{js_r19_probe}"
            );
        }
        let digraph_cpp = "struct DeadScope <% int x; %>;\n";
        let cpp_roles = classify_source_bytes_for_lang(digraph_cpp, SourceLang::Cpp20);
        assert!(
            verify_no_rogue_preprocessor_or_splice(digraph_cpp, &cpp_roles, SourceLang::Cpp20)
                .is_err()
        );

        // 4. R19-CRIT-Z-01 (Team A + Team B): All 12 real `RT_Z01..RT_Z12` pass AND all 4 Round-19 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R19: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `PoC S2-A`: `bvule` + `bvuge` sandwich masking `#xdeadbeef` corruption!
                MetaTheoremSpec {
                    id: "R19_POC_S2_A_BVULE_BVUGE_DEADBEEF",
                    title: "bvule + bvuge sandwich masking bvxor #xdeadbeef",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (bvxor (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) #xdeadbeef) (bvnot payload)))\n(define-fun concl_ok () Bool (and (bvule (broken_dec buf_cap (enc_tag v) (enc_pay v)) (bvxor v #xdeadbeef)) (bvuge (broken_dec buf_cap (enc_tag v) (enc_pay v)) (bvxor v #xdeadbeef))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "concl_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `PoC S2-B` (Team B): `bvule` + `bvuge` sandwich masking 31-bit lossy truncation!
                MetaTheoremSpec {
                    id: "R19_POC_S2_B_LOSSY_31BIT_BVULE_BVUGE",
                    title: "bvule + bvuge sandwich masking 31-bit lossy decoder",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_lossy_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (bvand (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) #x00000001) (bvor payload #x00000002)))\n(define-fun concl_lossy () Bool (and (bvule (broken_lossy_dec buf_cap (enc_tag v) (enc_pay v)) (bvand v #x00000001)) (bvuge (broken_lossy_dec buf_cap (enc_tag v) (enc_pay v)) (bvand v #x00000001))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "concl_lossy",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `PoC S2-C` (Team B): top-level `(and (bvule (post_fix ...) v) (bvuge (post_fix ...) v))`!
                MetaTheoremSpec {
                    id: "R19_POC_S2_C_CALLSITE_POST_COMP_BVULE_BVUGE",
                    title: "top-level (and (bvule (post_fix ...) v) (bvuge (post_fix ...) v))",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (concat ((_ extract 15 0) payload) ((_ extract 31 16) payload))) (bvnot payload)))\n(define-fun post_fix ((tag (_ BitVec 8)) (raw (_ BitVec 32))) (_ BitVec 32) (ite (bvult tag #xff) raw (concat ((_ extract 15 0) raw) ((_ extract 31 16) raw))))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(and (bvule (post_fix (enc_tag v) (broken_dec buf_cap (enc_tag v) (enc_pay v))) v) (bvuge (post_fix (enc_tag v) (broken_dec buf_cap (enc_tag v) (enc_pay v))) v))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `POC_S2_B` (Team A): 1-bit width-padded cross-sort `(unbias33 (broken_dec33 ...)) = v` (`BitVec 33 -> BitVec 32`)!
                MetaTheoremSpec {
                    id: "R19_POC_S2_D_WIDTH_PADDED_33BIT_COMPENSATION",
                    title: "unbias33(broken_dec33(...)) = v cross-sort width-padded post-compensation",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec33 ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 33) (let ((raw (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (bvxor (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload) #xdeadbeef) (bvnot payload)))) (concat #b1 raw)))\n(define-fun unbias33 ((w (_ BitVec 33))) (_ BitVec 32) (ite (= ((_ extract 32 32) w) #b1) (bvxor ((_ extract 31 0) w) #xdeadbeef) #x00000000))\n",
                    premises: vec![("p_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(unbias33 (broken_dec33 buf_cap (enc_tag v) (enc_pay v)))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("short_1byte", "(is_short v)"),
                        ("long_5byte", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-19 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round20_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R20-CRIT-C-01 (Team B): ECMA-262 §12.9.4 string `LineContinuation` (`\\\n`, `\\\r\n`, `\\\r`) & unescaped `\r` refusal!
        let cont_js = "function main(): number {\n    const a: string = \"ab\\\ncd\";\n    const b: string = \"ab\\\r\ncd\";\n    const c: string = \"ab\\\rcd\";\n    return a.length + b.length + c.length;\n}\n";
        let cont_parsed = parse_program(cont_js).expect("String LineContinuation must lex/parse");
        crate::frontend::typecheck_program(&cont_parsed).unwrap();
        let cont_mir = lower_to_mir(&cont_parsed).unwrap();
        let cont_snap = crate::ir::interpret_mir(&cont_mir, crate::ir::EvalConfig::default());
        assert_eq!(
            cont_snap.return_val.as_deref(),
            Some("12"),
            "Each `ab\\<LT>cd` must have length 4 (total 12), not 5!"
        );
        let lf_cont_js =
            "function main(): number {\n    const a: string = \"ab\\\ncd\";\n    return a.length;\n}\n";
        let cont_cpp = convert_js_to_cpp_roundtrip(lf_cont_js.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_cpp_to_js(&cont_cpp, None).unwrap(),
            lf_cont_js.as_bytes()
        );
        let crlf_cont_js = "function main(): number {\r\n    const a: string = \"ab\\\r\ncd\";\r\n    return a.length;\r\n}\r\n";
        let crlf_cpp = convert_js_to_cpp_roundtrip(crlf_cont_js.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_cpp_to_js(&crlf_cpp, None).unwrap(),
            crlf_cont_js.as_bytes()
        );
        assert!(parse_program(
            "function main(): number { const s: string = \"a\rb\"; return s.length; }\n"
        )
        .is_err());
        assert!(convert_js_to_cpp_roundtrip(
            b"function main(): number { const s: string = \"a\rb\"; return s.length; }\n",
            None
        )
        .is_err());

        // 2. R20-LOW-C-02 (Team B): Trailing `\r` in `console.log("abc\r")` preserved in `stdout_lines`!
        let cr_js = "function main(): number {\n    console.log(\"abc\\r\");\n    return 0;\n}\n";
        let cr_mir = lower_to_mir(&parse_program(cr_js).unwrap()).unwrap();
        let cr_snap = crate::ir::interpret_mir(&cr_mir, crate::ir::EvalConfig::default());
        assert_eq!(cr_snap.stdout_lines, vec!["abc\r".to_string()]);
        let proc_snap = crate::backend::parse_process_output(Some(0), "abc\r\n__RETURN__:0\n", "");
        assert_eq!(proc_snap.stdout_lines, vec!["abc\r".to_string()]);

        // 3. R20-A-CRIT-05 (Team A): `MakeClosure` canonical lambda parameter `a_{idx}` & C++20 `return` vs `void` enforcement!
        let clo_src = "function main(): number {\n    let k: number = 100;\n    const f: (x: number) => number = (x: number): number => x + k;\n    return f(7);\n}\n";
        let clo_mir = lower_to_mir(&parse_program(clo_src).unwrap()).unwrap();
        let clean_clo_cpp = emit_cpp_program(&clo_mir).unwrap();
        let clean_clo_cs = emit_csharp_program(&clo_mir).unwrap();
        assert!(paste_back_cpp_to_js(&clean_clo_cpp).is_ok());
        assert!(paste_back_csharp_to_js(&clean_clo_cs).is_ok());

        let shadow_cap_cpp = clean_clo_cpp
            .replacen("(double a_0)", "(Rec_Env_0 cap_env)", 1)
            .replacen("(cap_env, a_0)", "(cap_env, cap_env)", 1);
        assert!(paste_back_cpp_to_js(&shadow_cap_cpp).is_err());
        let missing_ret_cpp = clean_clo_cpp.replacen("{ return fn_closure_", "{ fn_closure_", 1);
        assert!(paste_back_cpp_to_js(&missing_ret_cpp).is_err());
        let shadow_cap_cs = clean_clo_cs
            .replacen("(double a_0)", "(Rec_Env_0 cap_env)", 1)
            .replacen("(cap_env, a_0)", "(cap_env, cap_env)", 1);
        assert!(paste_back_csharp_to_js(&shadow_cap_cs).is_err());

        // 4. R20-A-HIGH-01 & R20-CRIT-I-01 (Team A + Team B): Ternary in parens, `async\n(x): Ret =>`, & `class\nextends`!
        for js_r20_probe in [
            "\"use strict\";\nlet await = 10; let g = 2;\nfunction main() {\n    const x = (0, true ? 1 : 2)\n    / await / g;\n    const s = \"/*\";\n    // */ => { const p = `/`;\n    let homoglyph_\u{0430} = 1;\n    return x + homoglyph_\u{0430};\n    // ` }\n}\n",
            "\"use strict\";\nconst async = x => x; let await = 10; let g = 2;\nfunction main() {\n    const x = async\n    (1)\n    / await / g;\n    const s = \"/*\";\n    // */ : number => { const p = `/`;\n    let homoglyph_\u{0430} = 2;\n    return x + homoglyph_\u{0430};\n    // ` }\n}\n",
            "\"use strict\";\nconst await = 10, g = 2, foo = _ => Object;\nasync function outer() {\n    class C {\n        f = class\n        extends (foo(await / `/` / g)) {}\n    }\n    let homoglyph_\u{0430} = 3;\n    return homoglyph_\u{0430};\n}\nconst _bal = \"`\";\n",
            "\"use strict\";\nconst await = 10, g = 2;\nasync function outer() {\n    class C {\n        f = class\n        extends (Object) {}\n        [await / `/` / g]\n    }\n    let homoglyph_\u{0430} = 4;\n    return homoglyph_\u{0430};\n}\nconst _bal = \"`\";\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r20_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r20.js", js_r20_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-20 JS probe:\n{js_r20_probe}"
            );
        }

        // 5. R20-A-CRIT-03, R20-A-CRIT-04, & R20-CRIT-Z-01: All 12 real `RT_Z01..RT_Z12` pass AND all 5 Round-20 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R20: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `PoC_S2_A` (Team B): Unanchored `Bool = Bool` conclusion `(concl_lhs v) = (concl_rhs v)`!
                MetaTheoremSpec {
                    id: "R20_POC_S2_A_UNANCHORED_BOOL_EQ_CONCL",
                    title: "(concl_lhs v) = (concl_rhs v) bypassing literal true/false check",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(define-fun broken_fn ((x (_ BitVec 8))) (_ BitVec 8) (bvxor x #xff))\n(define-fun concl_lhs ((x (_ BitVec 8))) Bool (= (bvxor (broken_fn x) #xff) x))\n(define-fun concl_rhs ((x (_ BitVec 8))) Bool (= x x))\n",
                    premises: vec![("p_pos", "(bvugt v #x00)")],
                    lhs_expr: "(concl_lhs v)",
                    rhs_expr: "(concl_rhs v)",
                    branch_guards: vec![
                        ("low", "(bvult v #x80)"),
                        ("high", "(bvuge v #x80)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `PoC_S2_B` (Team B): `>= 1`-arity `declare-fun raw_src` 1-bit lossy shared equality!
                MetaTheoremSpec {
                    id: "R20_POC_S2_B_UNARY_DECLARE_FUN_LOSSY_SHARED",
                    title: "declare-fun raw_src(x) masked to 1 bit on both sides",
                    logic: "QF_UFBV",
                    declarations: "(declare-fun raw_src ((_ BitVec 8)) (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(define-fun bad_emit ((x (_ BitVec 8))) (_ BitVec 8) (bvand (raw_src x) #x01))\n(define-fun bad_spec ((x (_ BitVec 8))) (_ BitVec 8) (bvand (raw_src x) #x01))\n",
                    premises: vec![("p_idx", "(bvult idx #x80)")],
                    lhs_expr: "(bad_emit idx)",
                    rhs_expr: "(bad_spec idx)",
                    branch_guards: vec![
                        ("idx_zero", "(= idx #x00)"),
                        ("idx_nonzero", "(distinct idx #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `PoC_S2_C` (Team B & `R20-A-CRIT-04` Team A): `(Array ...)` post-call compensation masking `#xfe` corruption!
                MetaTheoremSpec {
                    id: "R20_POC_S2_C_ARRAY_POST_COMPENSATION",
                    title: "unscramble_get(buggy_store(arr, idx, val), idx) = val",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store arr idx (bvxor val #xfe)))\n(define-fun unscramble_get ((a (Array (_ BitVec 8) (_ BitVec 8))) (l (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 8) (ite (bvult i l) (bvxor (select a i) #xfe) #x00))\n",
                    premises: vec![("p_ib", "(bvult idx len)")],
                    lhs_expr: "(unscramble_get buggy_store len idx)",
                    rhs_expr: "val",
                    branch_guards: vec![
                        ("z", "(= idx #x00)"),
                        ("nz", "(distinct idx #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R20-A-CRIT-03` PoC 1: Single `define-fun` arg + bare constant in `can_be_partial_encoder`!
                MetaTheoremSpec {
                    id: "R20_POC_S2_D_SINGLE_DF_ARG_PARTIAL_ENCODER",
                    title: "fix_dec(buf_cap, corrupt_enc(v)) = v with only 1 define-fun argument",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun corrupt_enc ((x (_ BitVec 8))) (_ BitVec 8) (bvxor (bvand x #x7f) #x55))\n(define-fun fix_dec ((cap (_ BitVec 8)) (raw (_ BitVec 8))) (_ BitVec 8) (ite (bvuge cap #x01) (bvand (bvxor raw #x55) #x7f) #xff))\n",
                    premises: vec![
                        ("p_cap", "(bvuge buf_cap #x01)"),
                        ("p_7bit", "(= (bvand v #x80) #x00)"),
                    ],
                    lhs_expr: "(fix_dec buf_cap (corrupt_enc v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("v0", "(= v #x00)"),
                        ("v1", "(distinct v #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R20-A-CRIT-03` PoC 2: Slack parameter `buf_cap` faking non-injectivity in `can_be_partial_encoder`!
                MetaTheoremSpec {
                    id: "R20_POC_S2_E_SLACK_PARAM_FAKE_LOSSINESS",
                    title: "outer_fix(buggy_emit(v, buf_cap), id_tag(v)) = v",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun buggy_emit ((x (_ BitVec 8)) (c (_ BitVec 8))) (_ BitVec 8) (ite (bvuge c #x01) (bvxor x #xaa) #x00))\n(define-fun low_bit ((x (_ BitVec 8))) (_ BitVec 8) (bvand x #x01))\n(define-fun outer_fix ((raw (_ BitVec 8)) (lb (_ BitVec 8))) (_ BitVec 8) (bvor (bvxor raw #xaa) lb))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap #x01)")],
                    lhs_expr: "(outer_fix (buggy_emit v buf_cap) (low_bit v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("even", "(= (low_bit v) #x00)"),
                        ("odd", "(= (low_bit v) #x01)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-20 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round21_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";

        // 1. R21-A-CRIT-06: ECMA-262 `U+2028` / `U+2029` `LineTerminator` in `//` and `/* ... */` comments!
        let ls_line_comment_js =
            "function main(): number {\n  // comment \u{2028} return 999;\n  return 42;\n}\n";
        let ls_mir = lower_to_mir(&parse_program(ls_line_comment_js).unwrap()).unwrap();
        let ls_snap = crate::ir::interpret_mir(&ls_mir, crate::ir::EvalConfig::default());
        assert_eq!(ls_snap.return_val.as_deref(), Some("999"));

        let ls_block_asi_js = "function side(): void { console.log(\"SIDE_EFFECT_RAN\"); }\nfunction helper(): void { return /* \u{2028} */ side(); }\nfunction main(): number { helper(); return 7; }\n";
        assert!(
            parse_program(ls_block_asi_js).is_err(),
            "return /* U+2028 */ expr must be rejected under ECMA-262 §14.10 [no LineTerminator here]"
        );

        // 2. R21-A-CRIT-07: Non-terminating loop `while (i > 0) { i = (i + 1) - 1; }` preserved in `paste_back_cpp_to_js`!
        let spin_js = "function spin(x: number): number {\n    if (x > 0) {\n        let i: number = x;\n        while (i > 0) { i = (i + 1) - 1; }\n        return 111;\n    }\n    return 222;\n}\nfunction main(): number { return spin(1); }\n";
        let spin_mir = lower_to_mir(&parse_program(spin_js).unwrap()).unwrap();
        let spin_cpp = emit_cpp_program(&spin_mir).unwrap();
        assert!(paste_back_cpp_to_js(&spin_cpp).is_ok());

        // 3. R21-HIGH-C-01 & R21-A-HIGH-02: Mode B `paste_back_cpp_to_js` & `paste_back_csharp_to_js` rejections!
        let base_str_js =
            "function main(): number {\n    let s: string = \"ok\";\n    return s.length;\n}\n";
        let base_str_mir = lower_to_mir(&parse_program(base_str_js).unwrap()).unwrap();
        let base_str_cpp = emit_cpp_program(&base_str_mir).unwrap();
        let base_str_cs = emit_csharp_program(&base_str_mir).unwrap();
        assert!(paste_back_cpp_to_js(&base_str_cpp.replacen("\"ok\"", "\"o\nk\"", 1)).is_err());
        assert!(paste_back_csharp_to_js(&base_str_cs.replacen("\"ok\"", "\"o\nk\"", 1)).is_err());

        for bad_cpp_r21 in [
            // Missing `;` after `struct Rec_Pt { ... }`
            format!("{CPP_RUNTIME_PRELUDE}\nstruct Rec_Pt;\nstruct Rec_Pt {{\n    double f_x;\n    explicit Rec_Pt(double p_x) : f_x(std::move(p_x)) {{}}\n}}\ndouble fn_main() {{ [[maybe_unused]] std::shared_ptr<Rec_Pt> v_q = std::shared_ptr<Rec_Pt>(new Rec_Pt{{(1.0)}}); return (v_q)->f_x; }}\n{main_epilogue}"),
            // `-Wself-assign-overloaded` on `std::string`
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] std::string v_s = std::string(\"hi\"); v_s = v_s; return static_cast<double>(v_s.size()); }}\n{main_epilogue}"),
            // `-Wunused-but-set-parameter` (`v_x` assigned without `[[maybe_unused]]` and never read)
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_h(double v_x);\ndouble fn_main();\ndouble fn_h(double v_x) {{ v_x = (2.0); return (10.0); }}\ndouble fn_main() {{ return fn_h((1.0)); }}\n{main_epilogue}"),
            // `-Wlogical-op-parentheses` (`&&` unparenthesized inside `||`)
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] bool v_a = true; [[maybe_unused]] bool v_b = false; [[maybe_unused]] bool v_c = true; if (v_a && v_b || v_c) {{ return (1.0); }} return (0.0); }}\n{main_epilogue}"),
            // `-Wliteral-range` underflow `(1e-400)`
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] double v_x = (1e-400); return v_x; }}\n{main_epilogue}"),
        ] {
            assert!(
                paste_back_cpp_to_js(&bad_cpp_r21).is_err(),
                "Expected invalid C++20 to be refused in R21:\n{bad_cpp_r21}"
            );
        }

        // 4. R21-CRIT-I-01, R21-A-CRIT-04, & R21-A-CRIT-05: All 4 JS lexical probes caught!
        for js_r21_probe in [
            "\"use strict\";\nconst async = (a, b) => b;\nlet await = 10, g = 2;\nfunction main() {\n    const f = true ? async(true ? .5 : 2, await / `/;/*` / g) : y => y;\n    let homoglyph_\u{0430} = 42;\n    // */ 0); const _b = \"`\";\n    return homoglyph_\u{0430} + (f ? 0 : 0);\n}\n",
            "\"use strict\";\nasync function main() {\n    let x, res = 0;\n    const C = class extends class {} {}\n    try {\n        x = await / ` /i;\n        let homoglyph_\u{0430} = 99;\n        res = homoglyph_\u{0430};\n        const _close = \"`\"; // \"\n    } catch {}\n    return res + (C ? 0 : 0);\n}\n",
            "async function outer() {\n    class C {\n        f = \"hi\"\n        .5() {}\n        [await /`/g]() { return 1; }\n    }\n    const \u{0430} = 42;\n    return new C().f.length + \u{0430};\n}\n// `\nfunction main() { return 1337; }\n",
            "function wrap() {\n    let await = 8;\n    async function inner() {\n        const o = {\n            \"m\"(a = await / 2 + \")/\", b = await / 2 + \"`\") { return a + b; }\n        };\n        const \u{043e} = 10;\n        return o[\"m\"]().length + \u{043e};\n    }\n    return inner;\n}\n// ` )}}}\nfunction main() { return 2026; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r21_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r21.js", js_r21_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-21 JS probe:\n{js_r21_probe}"
            );
        }

        // 5. R21-CRIT-Z-01, R21-A-CRIT-02, & R21-A-CRIT-03: All 12 real `RT_Z01..RT_Z12` pass AND all 4 Round-21 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R21: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `PoC S2-A` (Team B): Outer `(select (unscramble_arr buggy_store len idx) idx) = val`!
                MetaTheoremSpec {
                    id: "R21_POC_S2_A_SELECT_ARRAY_POST_COMPENSATION",
                    title: "(select (unscramble_arr buggy_store len idx) idx) = val",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store arr idx (bvxor val #xfe)))\n(define-fun unscramble_arr ((a (Array (_ BitVec 8) (_ BitVec 8))) (l (_ BitVec 8)) (i (_ BitVec 8))) (Array (_ BitVec 8) (_ BitVec 8)) (ite (bvult i l) (store a i (bvxor (select a i) #xfe)) (store a i (bvnot (select a i)))))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (select (unscramble_arr buggy_store len idx) idx) val) (= (select buggy_store other_idx) (select arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= idx #x00)"),
                        ("nz", "(distinct idx #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `PoC S2-B` (Team B & `R21-A-CRIT-02` Team A): `(select <Array _ Bool> k1) = (select base_arr k2)`!
                MetaTheoremSpec {
                    id: "R21_POC_S2_B_BOOL_ARRAY_SELECT_UNANCHORED_EQ",
                    title: "(select (lhs_arr base_arr k1 v) k1) = (select base_arr k2)",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const base_arr (Array (_ BitVec 8) Bool))\n(declare-const v (_ BitVec 8))\n(declare-const k1 (_ BitVec 8))\n(declare-const k2 (_ BitVec 8))\n(define-fun broken_enc ((x (_ BitVec 8))) (_ BitVec 8) (ite (= x #x00) #x01 (ite (bvult x #x80) (bvxor x #xde) (bvxor x #xad))))\n(define-fun lhs_arr ((a (Array (_ BitVec 8) Bool)) (k (_ BitVec 8)) (x (_ BitVec 8))) (Array (_ BitVec 8) Bool) (store a k (ite (and (bvult x #x80) (= (bvxor (broken_enc x) #xde) x)) (not (select a k)) (select a k))))\n",
                    premises: vec![
                        ("p_v_pos", "(bvugt v #x00)"),
                        ("p_k_rel", "(= (select base_arr k2) (ite (bvult v #x80) (not (select base_arr k1)) (select base_arr k1)))"),
                    ],
                    lhs_expr: "(select (lhs_arr base_arr k1 v) k1)",
                    rhs_expr: "(select base_arr k2)",
                    branch_guards: vec![
                        ("lo", "(bvult v #x80)"),
                        ("hi", "(bvuge v #x80)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `PoC S2-C` (Team B): `(obs_proj (broken_compile v)) = (obs_proj v)`!
                MetaTheoremSpec {
                    id: "R21_POC_S2_C_LOSSY_OBS_PROJ_CORRUPTED_COMPILE",
                    title: "(obs_proj (broken_compile v)) = (obs_proj v)",
                    logic: "QF_UFBV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-fun obs_proj ((_ BitVec 32)) (_ BitVec 32))\n(define-fun broken_compile ((x (_ BitVec 32))) (_ BitVec 32) (ite (= (bvand x #x00000001) #x00000000) (bvxor x #xdead0000) (bvxor x #xbeef0000)))\n",
                    premises: vec![
                        ("p_even_blind", "(=> (= (bvand v #x00000001) #x00000000) (= (obs_proj (bvxor v #xdead0000)) (obs_proj v)))"),
                        ("p_odd_blind", "(=> (distinct (bvand v #x00000001) #x00000000) (= (obs_proj (bvxor v #xbeef0000)) (obs_proj v)))"),
                    ],
                    lhs_expr: "(obs_proj (broken_compile v))",
                    rhs_expr: "(obs_proj v)",
                    branch_guards: vec![
                        ("even", "(= (bvand v #x00000001) #x00000000)"),
                        ("odd", "(distinct (bvand v #x00000001) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R21-A-CRIT-03` (Team A): Premise-bound `(Array ...)` post-call compensation!
                MetaTheoremSpec {
                    id: "R21_POC_S2_D_ARRAY_PREMISE_POST_COMP",
                    title: "(= fwd_pool (compensated_pool ...)) in premise",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const base_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_decomp_pool ((p (Array (_ BitVec 8) (_ BitVec 32))) (i (_ BitVec 8)) (v (_ BitVec 32))) (Array (_ BitVec 8) (_ BitVec 32)) (store p i (bvxor v #xdeadbeef)))\n(define-fun compensated_pool ((p (Array (_ BitVec 8) (_ BitVec 32))) (i (_ BitVec 8)) (v (_ BitVec 32))) (Array (_ BitVec 8) (_ BitVec 32)) (store (broken_decomp_pool p i v) i (bvxor (select (broken_decomp_pool p i v) i) #xdeadbeef)))\n",
                    premises: vec![
                        ("p_in_bounds", "(bvult idx pool_len)"),
                        ("p_other_diff", "(distinct other_idx idx)"),
                        ("p_fwd_bound", "(= fwd_pool (compensated_pool base_pool idx sym_id))"),
                    ],
                    lhs_expr: "(and (= (select fwd_pool idx) sym_id) (= (select fwd_pool other_idx) (select base_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= idx #x00)"),
                        ("nz", "(distinct idx #x00)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-21 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round22_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";

        // 1. R22-A-HIGH-01 & R22-HIGH-C-01: Scalar `-Werror,-Wself-assign`, parenthesized `-Werror,-Wlogical-op-parentheses`, & C# `Func<void>` / `Action<>`!
        for bad_cpp_r22 in [
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] double v_x = (1.0); v_x = v_x; return v_x; }}\n{main_epilogue}"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] bool v_a = true; [[maybe_unused]] bool v_b = false; [[maybe_unused]] bool v_c = true; [[maybe_unused]] bool v_d = (v_a && v_b || v_c); return ((v_d) ? (1.0) : (0.0)); }}\n{main_epilogue}"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_h([[maybe_unused]] std::function<double(void)> v_cb);\ndouble fn_main();\ndouble fn_h([[maybe_unused]] std::function<double(void)> v_cb) {{ return (0.0); }}\ndouble fn_main() {{ return (0.0); }}\n{main_epilogue}"),
        ] {
            assert!(
                paste_back_cpp_to_js(&bad_cpp_r22).is_err(),
                "Expected invalid C++20 to be refused in R22:\n{bad_cpp_r22}"
            );
        }

        let void_cb_js = "function helper(cb: () => void): number { cb(); return 1; }\nfunction main(): number { return helper((): void => {}); }\n";
        let clean_void_cb_cs =
            emit_csharp_program(&lower_to_mir(&parse_program(void_cb_js).unwrap()).unwrap())
                .unwrap();
        assert!(paste_back_csharp_to_js(&clean_void_cb_cs).is_ok());
        assert!(
            paste_back_csharp_to_js(&clean_void_cb_cs.replace("Action ", "Func<void> ")).is_err()
        );
        assert!(
            paste_back_csharp_to_js(&clean_void_cb_cs.replace("Action ", "Action<> ")).is_err()
        );

        // 2. R22-A-CRIT-04, R22-A-CRIT-05, & R22-CRIT-I-01: `?.5` brace/rparen trackers, `1.()` / `1e+1()` methods, & `f = a => {}\n [await /`/g]`!
        for js_r22_probe in [
            "\"use strict\";\nfunction main() {\n    const x = false ?.5 : { a: 1 } / 1; const t = `/`;\n    let homoglyph_\u{0430} = 42;\n    return homoglyph_\u{0430} + (x ? 0 : 0) + (t ? 0 : 0);\n}\n// ` }\n",
            "\"use strict\";\nconst _ = false?.5 : {} / 2 + \"/`\";\nfunction unemitted_secret() {\n    let homoglyph_\u{0430} = 1000;\n    return homoglyph_\u{0430};\n}\n// `\nfunction main() { return unemitted_secret() + 337; }\n",
            "\"use strict\";\nasync function inner() {\n    const o = {\n        1.() {\n            let await = 8;\n            let x = await / 2; const t = `/`;\n            return x + (t ? 0 : 0);\n        }\n    };\n    let homoglyph_\u{0430} = 10;\n    return o[1]() + homoglyph_\u{0430};\n}\n// ` }}}\nfunction main() { return 42; }\n",
            "\"use strict\";\nasync function outer() {\n    class C {\n        f = a => {}\n        [await /`/g]() { return 1; }\n    }\n    let homoglyph_\u{0430} = 42;\n    return homoglyph_\u{0430} + (C ? 0 : 0);\n}\n// `]}}\nfunction main() { return 1; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r22_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r22.js", js_r22_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-22 JS probe:\n{js_r22_probe}"
            );
        }

        // 3. R22-A-CRIT-02, R22-A-CRIT-03, & R22-CRIT-Z-01: All 12 real `RT_Z01..RT_Z12` pass AND all 5 Round-22 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R22: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R22-A-CRIT-02` (Team A): Body-internal `0`-arity `buggy_store` inside `unscramble_arr(len, idx)`!
                MetaTheoremSpec {
                    id: "R22_A_POC_S2_A_INTERNAL_ARRAY_POST_COMP",
                    title: "(select (unscramble_arr len idx) idx) = val",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store arr idx (bvxor val #xfe)))\n(define-fun unscramble_arr ((l (_ BitVec 8)) (i (_ BitVec 8))) (Array (_ BitVec 8) (_ BitVec 8)) (ite (bvult i l) (store buggy_store i (bvxor (select buggy_store i) #xfe)) (store buggy_store i (bvnot (select buggy_store i)))))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (select (unscramble_arr len idx) idx) val) (= (select buggy_store other_idx) (select arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R22-A-CRIT-03` (Team A): `define-fun`-wrapped premise `blind_prem` + `(select (obs_arr (broken_compile v)) k)`!
                MetaTheoremSpec {
                    id: "R22_A_POC_S2_B_DEFINE_FUN_PREM_AND_SELECT_UF_PROJ",
                    title: "(select (obs_arr (broken_compile v)) k) = (select (obs_arr v) k)",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const v1 (_ BitVec 32))\n(declare-const v2 (_ BitVec 32))\n(declare-const k (_ BitVec 8))\n(declare-fun obs_arr ((_ BitVec 32)) (Array (_ BitVec 8) (_ BitVec 32)))\n(define-fun broken_compile ((x (_ BitVec 32))) (_ BitVec 32) (ite (= (bvand x #x00000001) #x00000000) (bvxor x #xdead0000) (bvxor x #xbeef0000)))\n(define-fun blind_prem ((x (_ BitVec 32)) (idx (_ BitVec 8))) Bool (ite (= (bvand x #x00000001) #x00000000) (= (select (obs_arr (bvxor x #xdead0000)) idx) (select (obs_arr x) idx)) (= (select (obs_arr (bvxor x #xbeef0000)) idx) (select (obs_arr x) idx))))\n",
                    premises: vec![
                        ("p_blind1", "(blind_prem v1 k)"),
                        ("p_blind2", "(blind_prem v2 k)"),
                    ],
                    lhs_expr: "(and (= (select (obs_arr (broken_compile v1)) k) (select (obs_arr v1) k)) (= (select (obs_arr (broken_compile v2)) k) (select (obs_arr v2) k)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("even", "(= (bvand v1 #x00000001) #x00000000)"),
                        ("odd", "(distinct (bvand v1 #x00000001) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R22-CRIT-Z-01` `PoC S2-A1` (Team B): `0`-arity `(select compensated_store idx) = val`!
                MetaTheoremSpec {
                    id: "R22_POC_S2_A1_ZERO_ARITY_SELECT_POST_COMPENSATION",
                    title: "(select compensated_store idx) = val",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store arr idx (bvxor val #xfe)))\n(define-fun compensated_store () (Array (_ BitVec 8) (_ BitVec 8)) (ite (bvult idx len) (store buggy_store idx (bvxor (select buggy_store idx) #xfe)) (store buggy_store idx (bvnot (select buggy_store idx)))))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (select compensated_store idx) val) (= (select buggy_store other_idx) (select arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R22-CRIT-Z-01` `PoC S2-A2` (Team B): Nested 2D `(select (select (unscramble_2d ...) r) c) = val`!
                MetaTheoremSpec {
                    id: "R22_POC_S2_A2_NESTED_2D_SELECT_POST_COMPENSATION",
                    title: "(select (select (unscramble_2d buggy_2d len r c) r) c) = val",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const mat (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))\n(declare-const len (_ BitVec 8))\n(declare-const r (_ BitVec 8))\n(declare-const c (_ BitVec 8))\n(declare-const other_r (_ BitVec 8))\n(declare-const other_c (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_2d () (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))) (store mat r (store (select mat r) c (bvxor val #xfe))))\n(define-fun unscramble_2d ((m (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8)))) (l (_ BitVec 8)) (ri (_ BitVec 8)) (ci (_ BitVec 8))) (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))) (ite (bvult ri l) (store m ri (store (select m ri) ci (bvxor (select (select m ri) ci) #xfe))) (store m ri (store (select m ri) ci (bvnot (select (select m ri) ci))))))\n",
                    premises: vec![
                        ("p_ib", "(bvult r len)"),
                        ("p_or", "(distinct other_r r)"),
                        ("p_oc", "(distinct other_c c)"),
                    ],
                    lhs_expr: "(and (= (select (select (unscramble_2d buggy_2d len r c) r) c) val) (= (select (select buggy_2d r) other_c) (select (select mat r) other_c)) (= (select buggy_2d other_r) (select mat other_r)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= r #x00)"), ("nz", "(distinct r #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R22-CRIT-Z-01` `PoC S2-B2` (Team B): `0`-arity `(select obs_arr (broken_compile v)) = (select obs_arr v)`!
                MetaTheoremSpec {
                    id: "R22_POC_S2_B2_DUAL_ARRAY_OBS_PROJECTION_CORRUPTED_COMPILE",
                    title: "(select obs_arr (broken_compile v)) = (select obs_arr v)",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const w (_ BitVec 32))\n(declare-const obs_arr (Array (_ BitVec 32) (_ BitVec 32)))\n(define-fun broken_compile ((x (_ BitVec 32))) (_ BitVec 32) (ite (= (bvand x #x00000001) #x00000000) (bvxor x #xdead0000) (bvxor x #xbeef0000)))\n",
                    premises: vec![
                        ("p_v_blind", "(ite (= (bvand v #x00000001) #x00000000) (= (select obs_arr (bvxor v #xdead0000)) (select obs_arr v)) (= (select obs_arr (bvxor v #xbeef0000)) (select obs_arr v)))"),
                        ("p_w_blind", "(ite (= (bvand w #x00000001) #x00000000) (= (select obs_arr (bvxor w #xdead0000)) (select obs_arr w)) (= (select obs_arr (bvxor w #xbeef0000)) (select obs_arr w)))"),
                    ],
                    lhs_expr: "(and (= (select obs_arr (broken_compile v)) (select obs_arr v)) (= (select obs_arr (broken_compile w)) (select obs_arr w)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("even", "(= (bvand v #x00000001) #x00000000)"),
                        ("odd", "(distinct (bvand v #x00000001) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-22 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round23_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";

        // 1. R23-A-CRIT-07 & R23-CRIT-C-01: `> 16`-parameter closure / function rejected across typecheck, C# emitter, & C++20 `paste-back`!
        let js_17_clo = "function main(): number {\n    const f: (p1: number, p2: number, p3: number, p4: number, p5: number, p6: number, p7: number, p8: number, p9: number, p10: number, p11: number, p12: number, p13: number, p14: number, p15: number, p16: number, p17: number) => number = (a1: number, a2: number, a3: number, a4: number, a5: number, a6: number, a7: number, a8: number, a9: number, a10: number, a11: number, a12: number, a13: number, a14: number, a15: number, a16: number, a17: number): number => a1 + a17;\n    return f(1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17);\n}\n";
        let p17 = parse_program(js_17_clo).unwrap();
        assert!(crate::frontend::typecheck_program(&p17).is_err());
        assert!(convert_js_to_csharp_roundtrip(js_17_clo.as_bytes(), None).is_err());

        let js_16_clo = "function main(): number {\n    const f: (p1: number, p2: number, p3: number, p4: number, p5: number, p6: number, p7: number, p8: number, p9: number, p10: number, p11: number, p12: number, p13: number, p14: number, p15: number, p16: number) => number = (a1: number, a2: number, a3: number, a4: number, a5: number, a6: number, a7: number, a8: number, a9: number, a10: number, a11: number, a12: number, a13: number, a14: number, a15: number, a16: number): number => a1 + a16;\n    return f(1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16);\n}\n";
        let cs_16 = convert_js_to_csharp_roundtrip(js_16_clo.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_csharp_to_js(&cs_16, None).unwrap(),
            js_16_clo.as_bytes()
        );

        let cpp_17_fn = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_h([[maybe_unused]] std::function<double(double,double,double,double,double,double,double,double,double,double,double,double,double,double,double,double,double)> v_cb);\ndouble fn_main();\ndouble fn_h([[maybe_unused]] std::function<double(double,double,double,double,double,double,double,double,double,double,double,double,double,double,double,double,double)> v_cb) {{ return (0.0); }}\ndouble fn_main() {{ return (0.0); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&cpp_17_fn).is_err());

        // 2. R23-A-HIGH-01 & R23-HIGH-C-01: Boolean self-comparison `b === b` (`-Wtautological-compare`) & `if (((v_x) == (1.0)))` (`-Wparentheses-equality`)!
        let self_eq_js = "function eqSelf(b: boolean): boolean {\n    return b === b;\n}\nfunction main(): number {\n    return eqSelf(true) ? 42 : 0;\n}\n";
        let self_eq_parsed = parse_program(self_eq_js).unwrap();
        crate::frontend::typecheck_program(&self_eq_parsed).unwrap();
        let self_eq_mir = lower_to_mir(&self_eq_parsed).unwrap();
        let self_eq_cpp = emit_cpp_program(&self_eq_mir).unwrap();
        assert!(self_eq_cpp.contains("static_cast<const decltype("));
        assert!(paste_back_cpp_to_js(&self_eq_cpp).is_ok());

        for bad_cpp_r23 in [
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] bool v_b = true; [[maybe_unused]] bool v_c = ((v_b) == (v_b)); return ((v_c) ? (1.0) : (0.0)); }}\n{main_epilogue}"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] double v_x = (1.0); if (((v_x) == (1.0))) {{ return (42.0); }} return (0.0); }}\n{main_epilogue}"),
        ] {
            assert!(
                paste_back_cpp_to_js(&bad_cpp_r23).is_err(),
                "Expected invalid C++20 to be refused in R23:\n{bad_cpp_r23}"
            );
        }

        // 3. R23-A-CRIT-05, R23-A-CRIT-06, & R23-CRIT-I-01: `1e+1(x = await / 2, ...)` & `static\n{ let x = await / 2; ... }`!
        for js_r23_probe in [
            "\"use strict\";\nlet await = 8;\nasync function inner() {\n    const o = {\n        1e+1(x = await / 2, y = `/`) { return x + (y ? 0 : 0); }\n    };\n    return o[10]();\n}\nfunction unemitted_secret() {\n    let homoglyph_\u{0430} = 1000;\n    return homoglyph_\u{0430};\n}\n// `); }; }\nfunction main() { return unemitted_secret() + 337; }\n",
            "\"use strict\";\nlet await = 8;\nconst _ = async function() {\n    const o = {\n        1e+1(x = await / 2, y = \"/`\") {\n            return x;\n        }\n    };\n    let homoglyph_\u{0430} = 38;\n    return o[10]() + homoglyph_\u{0430};\n};\n// ` )}}\nfunction main() { return 42; }\n",
            "let static = 1;\nstatic\n{\n    let await = 8;\n    let x = await / 2; const t = `/`;\n}\nfunction unemitted_secret() {\n    let homoglyph_\u{0430} = 1000;\n    return homoglyph_\u{0430};\n}\n// ` }\nfunction main() { return unemitted_secret() + 337; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r23_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r23.js", js_r23_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-23 JS probe:\n{js_r23_probe}"
            );
        }

        // 4. R23-A-CRIT-03, R23-A-CRIT-04, & R23-CRIT-Z-01: All 12 real `RT_Z01..RT_Z12` pass AND all 3 Round-23 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R23: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R23-A-CRIT-03` (Team A): `0`-arity scalar `compensated_read = (select src_arr idx)`!
                MetaTheoremSpec {
                    id: "R23_A_POC_S2_A_ZERO_ARITY_SCALAR_ARRAY_POST_COMP",
                    title: "compensated_read = (select src_arr idx)",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const src_arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const dst_arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(define-fun buggy_copy () (Array (_ BitVec 8) (_ BitVec 8)) (store dst_arr idx (bvxor (select src_arr idx) #xfe)))\n(define-fun compensated_read () (_ BitVec 8) (ite (bvult idx len) (bvxor (select buggy_copy idx) #xfe) (bvnot (select buggy_copy idx))))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= compensated_read (select src_arr idx)) (= (select buggy_copy other_idx) (select dst_arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R23-A-CRIT-04` (Team A): 2-hop `mid_read` + `bvneg` inside `(compensated_read len idx)`!
                MetaTheoremSpec {
                    id: "R23_A_POC_S2_B_TWO_HOP_BVNEG_ARRAY_POST_COMP",
                    title: "2-hop mid_read + bvneg array post-compensation",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const src_arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const dst_arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store dst_arr idx (bvneg (select src_arr idx))))\n(define-fun mid_read ((i (_ BitVec 8))) (_ BitVec 8) (bvadd (select buggy_store i) i))\n(define-fun compensated_read ((l (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 8) (ite (bvult i l) (bvneg (bvsub (mid_read i) i)) (bvnot (mid_read i))))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (compensated_read len idx) (select src_arr idx)) (= (select buggy_store other_idx) (select dst_arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R23-CRIT-Z-01` (Team B): 2-hop `read_buggy` `(_ BitVec 16)` inside `(unscramble_arr len idx) = val`!
                MetaTheoremSpec {
                    id: "R23_B_POC_S2_B_TWO_HOP_ARRAY_POST_COMPENSATION",
                    title: "2-hop BitVec 16 read_buggy array post-compensation",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store arr idx (bvxor (bvxor val idx) #xfe)))\n(define-fun read_buggy ((l (_ BitVec 8)) (k (_ BitVec 8))) (_ BitVec 16) (ite (bvult k l) (concat #xde (select buggy_store k)) (concat #xad (bvnot (select buggy_store k)))))\n(define-fun unscramble_arr ((l (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 8) (ite (bvult i l) (bvxor (bvxor ((_ extract 7 0) (read_buggy l i)) i) #xfe) (bvnot ((_ extract 7 0) (read_buggy l i)))))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (unscramble_arr len idx) val) (= (select buggy_store other_idx) (select arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-23 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round24_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";

        // 1. R24-A-CRIT-07 & R24-CRIT-C-01: `for (let i = 0; (() => i)() < a1 + ... + a16; i = i + 1)`
        //    packs 16+ outer free variables into `CondPack` (`1` closure parameter <= 16) and round-trips Mode A & Mode B!
        let js_for_16_free = "function main(): number {\n    const a1: number = 1; const a2: number = 2; const a3: number = 3; const a4: number = 4;\n    const a5: number = 5; const a6: number = 6; const a7: number = 7; const a8: number = 8;\n    const a9: number = 9; const a10: number = 10; const a11: number = 11; const a12: number = 12;\n    const a13: number = 13; const a14: number = 14; const a15: number = 15; const a16: number = 16;\n    let acc: number = 0;\n    for (let i: number = 0; ((): number => i)() < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16; i = i + 1) {\n        acc = acc + 1;\n    }\n    return acc;\n}\n";
        let p_for16 = parse_program(js_for_16_free).unwrap();
        crate::frontend::typecheck_program(&p_for16).unwrap();
        let mir_for16 = lower_to_mir(&p_for16).unwrap();
        let snap_for16 = crate::ir::interpret_mir(&mir_for16, crate::ir::EvalConfig::default());
        assert_eq!(snap_for16.return_val.as_deref(), Some("136"));
        let rt_cpp_16 = convert_js_to_cpp_roundtrip(js_for_16_free.as_bytes(), None).unwrap();
        let rt_cs_16 = convert_js_to_csharp_roundtrip(js_for_16_free.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_cpp_to_js(&rt_cpp_16, None).unwrap(),
            js_for_16_free.as_bytes()
        );
        assert_eq!(
            reverse_csharp_to_js(&rt_cs_16, None).unwrap(),
            js_for_16_free.as_bytes()
        );
        let live_cpp_16 = emit_cpp_program(&mir_for16).unwrap();
        let live_cs_16 = emit_csharp_program(&mir_for16).unwrap();
        let pb_cpp_16 = paste_back_cpp_to_js(&live_cpp_16).unwrap();
        let pb_cs_16 = paste_back_csharp_to_js(&live_cs_16).unwrap();
        assert_eq!(pb_cpp_16, pb_cs_16);
        let p2_for16 = parse_program(&pb_cpp_16).unwrap();
        crate::frontend::typecheck_program(&p2_for16).unwrap();
        let mir2_for16 = lower_to_mir(&p2_for16).unwrap();
        assert_eq!(
            paste_back_cpp_to_js(&emit_cpp_program(&mir2_for16).unwrap()).unwrap(),
            pb_cpp_16
        );
        assert_eq!(
            paste_back_csharp_to_js(&emit_csharp_program(&mir2_for16).unwrap()).unwrap(),
            pb_cs_16
        );

        // 2. R24-A-HIGH-01 & R24-HIGH-C-01: Multi-layer `if ((((v_x) == (1.0))))` & `for (; ((((v_x) != (0.0)))); )` rejected!
        for bad_cpp_r24 in [
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] double v_x = (1.0); if ((((v_x) == (1.0)))) {{ return (42.0); }} return (0.0); }}\n{main_epilogue}"),
            format!("{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] double v_x = (1.0); for (; ((((v_x) != (0.0)))); ) {{ v_x = (0.0); }} return v_x; }}\n{main_epilogue}"),
        ] {
            assert!(
                paste_back_cpp_to_js(&bad_cpp_r24).is_err(),
                "Expected multi-layer parenthesized equality C++20 to be refused in R24:\n{bad_cpp_r24}"
            );
        }

        // 3. R24-A-CRIT-06 & R24-CRIT-I-01: `for await (...)` in arrow default & `=> ++\n` multiline prefix `++`!
        for js_r24_probe in [
            "\"use strict\";\nlet await = 8;\nconst outer = (\n    f = async () => {\n        for await (const _x of []) {\n            const r = await /`/g;\n            return r ? 1 : 0;\n        }\n    },\n    g = await / 2 + \"`\"\n) => {\n    let homoglyph_\u{0430} = 42;\n    return homoglyph_\u{0430};\n};\n// ` };\nfunction main() { return 7; }\n",
            "\"use strict\";\nlet x = 0, g = 1;\nconst f = async () => ++\n    x + (await /`/g ? 1 : 0) + \"`\";\nlet homoglyph_\u{0430} = 42;\n// `;\nfunction main() { return homoglyph_\u{0430} + (f ? 0 : 0) + g; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r24_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r24.js", js_r24_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-24 JS probe:\n{js_r24_probe}"
            );
        }

        // 4. R24-A-CRIT-04, R24-A-CRIT-05, R24-CRIT-Z-01, & R24-CRIT-Z-02: All 12 real `RT_Z01..RT_Z12` pass AND all 3 Round-24 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R24: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R24-A-CRIT-04` & `R24-CRIT-Z-01`: `Bool`-channel bit-by-bit post-compensation!
                MetaTheoremSpec {
                    id: "R24_POC_BOOL_CHANNEL_BIT_POST_COMPENSATION",
                    title: "Bool-channel bit-by-bit post-compensation",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const val (_ BitVec 8))\n(define-fun buggy_store () (Array (_ BitVec 8) (_ BitVec 8)) (store arr idx (bvnot val)))\n(define-fun read_b0 ((i (_ BitVec 8))) Bool (= ((_ extract 0 0) (select buggy_store i)) #b1))\n(define-fun read_b1 ((i (_ BitVec 8))) Bool (= ((_ extract 1 1) (select buggy_store i)) #b1))\n(define-fun read_b2 ((i (_ BitVec 8))) Bool (= ((_ extract 2 2) (select buggy_store i)) #b1))\n(define-fun read_b3 ((i (_ BitVec 8))) Bool (= ((_ extract 3 3) (select buggy_store i)) #b1))\n(define-fun read_b4 ((i (_ BitVec 8))) Bool (= ((_ extract 4 4) (select buggy_store i)) #b1))\n(define-fun read_b5 ((i (_ BitVec 8))) Bool (= ((_ extract 5 5) (select buggy_store i)) #b1))\n(define-fun read_b6 ((i (_ BitVec 8))) Bool (= ((_ extract 6 6) (select buggy_store i)) #b1))\n(define-fun read_b7 ((i (_ BitVec 8))) Bool (= ((_ extract 7 7) (select buggy_store i)) #b1))\n(define-fun unscramble_via_bool ((l (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 8) (ite (bvult i l) (concat (ite (read_b7 i) #b0 #b1) (concat (ite (read_b6 i) #b0 #b1) (concat (ite (read_b5 i) #b0 #b1) (concat (ite (read_b4 i) #b0 #b1) (concat (ite (read_b3 i) #b0 #b1) (concat (ite (read_b2 i) #b0 #b1) (concat (ite (read_b1 i) #b0 #b1) (ite (read_b0 i) #b0 #b1)))))))) #x00))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx len)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (unscramble_via_bool len idx) val) (= (select buggy_store other_idx) (select arr other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R24-A-CRIT-05`: Decoy sibling-index `other_idx` bypass in `(read_checked buggy_pool other_idx idx)`!
                MetaTheoremSpec {
                    id: "R24_POC_DECOY_SIBLING_INDEX_POST_COMPENSATION",
                    title: "Decoy sibling-index bypass in CallSitePostCompensationForbidden",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun buggy_pool () (Array (_ BitVec 8) (_ BitVec 32)) (store fwd_pool idx (bvnot sym_id)))\n(define-fun read_checked ((p (Array (_ BitVec 8) (_ BitVec 32))) (dummy_i (_ BitVec 8)) (real_i (_ BitVec 8))) (_ BitVec 32) (ite (and (bvult real_i pool_len) (distinct dummy_i real_i)) (bvnot (select p real_i)) (select p dummy_i)))\n",
                    premises: vec![
                        ("p_in_bounds", "(bvult idx pool_len)"),
                        ("p_other_distinct", "(distinct other_idx idx)"),
                        ("p_decoy_hit", "(= (select fwd_pool other_idx) sym_id)"),
                    ],
                    lhs_expr: "(and (= (read_checked buggy_pool other_idx idx) sym_id) (= (select buggy_pool other_idx) (select fwd_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R24-CRIT-Z-02`: `0`-arity `buggy_store` captured inside partial-encoder argument `(read_buggy_lo idx)`!
                MetaTheoremSpec {
                    id: "R24_POC_PARTIAL_ENCODER_ZERO_ARITY_CAPTURE",
                    title: "0-arity buggy_store captured inside partial encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const idx (_ BitVec 8))\n(define-fun buggy_store () (_ BitVec 32) (bvnot v))\n(define-fun read_buggy_lo ((k (_ BitVec 8))) (_ BitVec 16) (bvxor ((_ extract 15 0) buggy_store) ((_ zero_extend 8) k)))\n(define-fun read_buggy_hi ((k (_ BitVec 8))) (_ BitVec 16) (bvxor ((_ extract 31 16) buggy_store) ((_ zero_extend 8) k)))\n(define-fun reconstruct_comp ((lo (_ BitVec 16)) (hi (_ BitVec 16)) (k (_ BitVec 8))) (_ BitVec 32) (bvnot (concat (bvxor hi ((_ zero_extend 8) k)) (bvxor lo ((_ zero_extend 8) k)))))\n",
                    premises: vec![("p_idx", "(bvult idx #x80)")],
                    lhs_expr: "(reconstruct_comp (read_buggy_lo idx) (read_buggy_hi idx) idx)",
                    rhs_expr: "v",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-24 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round25_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";

        // 1. R25-A-CRIT-07 & R25-CRIT-C-01: `CondPack_` reserved in JS typecheck AND unreserved to `RtCondPack_` in Mode B `paste-back`!
        let bad_user_condpack_js =
            "type CondPack_27 = { x: number };\nfunction main(): number { const r: CondPack_27 = { x: 999 }; return r.x; }\n";
        let parsed_cp = parse_program(bad_user_condpack_js).unwrap();
        assert!(crate::frontend::typecheck_program(&parsed_cp).is_err());

        let authored_condpack_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_CondPack_5;\nstruct Rec_CondPack_5 {{\n    double f_x;\n    explicit Rec_CondPack_5(double p_x) : f_x(std::move(p_x)) {{}}\n}};\ndouble fn_main();\ndouble fn_main() {{\n    [[maybe_unused]] std::shared_ptr<Rec_CondPack_5> v_r = std::shared_ptr<Rec_CondPack_5>(new Rec_CondPack_5{{(42.0)}});\n    return (v_r)->f_x;\n}}\n{main_epilogue}"
        );
        let pb_cp_js = paste_back_cpp_to_js(&authored_condpack_cpp).unwrap();
        assert!(pb_cp_js.contains("RtCondPack_5"));
        let pb_cp_parsed = parse_program(&pb_cp_js).unwrap();
        crate::frontend::typecheck_program(&pb_cp_parsed).unwrap();

        // 2. R25-A-HIGH-01: Raw C++20 trigraph `std::string("??=")` rejected in `paste_back_cpp_to_js`, while `"??="` in JS escapes cleanly!
        let trigraph_js =
            "function main(): number {\n    const s: string = \"??=\";\n    return s.length;\n}\n";
        let tg_mir = lower_to_mir(&parse_program(trigraph_js).unwrap()).unwrap();
        let tg_cpp = emit_cpp_program(&tg_mir).unwrap();
        assert!(tg_cpp.contains("?\\?="));
        assert!(paste_back_cpp_to_js(&tg_cpp).is_ok());
        let raw_tg_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] std::string v_s = std::string(\"??=\"); return static_cast<double>(v_s.size()); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&raw_tg_cpp).is_err());

        // 3. R25-HIGH-C-01: Unconditional self-recursion `function inf(x: number): number { return inf(x + 1); }` compiles cleanly under `clang++ -Werror`!
        let inf_rec_js =
            "function inf(x: number): number {\n    return inf(x + 1);\n}\nfunction main(): number {\n    return 42;\n}\n";
        let inf_parsed = parse_program(inf_rec_js).unwrap();
        crate::frontend::typecheck_program(&inf_parsed).unwrap();
        let inf_mir = lower_to_mir(&inf_parsed).unwrap();
        if let Some((cpp_bin, _)) = crate::backend::find_cpp_compiler() {
            let tmp_dir = std::env::temp_dir().join("babel_js_r25_inf_rec_test");
            let _ = std::fs::create_dir_all(&tmp_dir);
            let (_, snap) =
                crate::backend::compile_and_run_cpp(&cpp_bin, &inf_mir, &tmp_dir, "r25_inf_rec")
                    .unwrap();
            let _ = std::fs::remove_dir_all(&tmp_dir);
            assert_eq!(snap.return_val.as_deref(), Some("42"));
        }

        // 4. R25-A-CRIT-06, R25-CRIT-I-01, & R25-HIGH-I-01: ``class extends tag`` {}``, `++/\/*/.x`, & semicolon-less `type Pt = { ... }\n`!
        let no_semi_type_js =
            "type Pt = { x: number, y: number }\nfunction main(): number { return 0; }\n";
        let no_semi_roles = classify_source_bytes_for_lang(no_semi_type_js, SourceLang::Js);
        let (_, rec_aliases) = extract_js_top_outline(no_semi_type_js, &no_semi_roles);
        assert_eq!(rec_aliases.len(), 1);
        assert_eq!(rec_aliases[0], "Pt");

        for js_r25_probe in [
            "function tag() { return class {}; }\nconst x = class extends tag`` {} / 1 + \"a/b/*\".length;\nconst homoglyph_\u{0430} = 42;\nfunction main() { return homoglyph_\u{0430} + (x ? 0 : 0); }\n// */\n",
            "function Base() {}\nconst x = class extends (Base) {} / 1 + \"a/b/*\".length;\nconst homoglyph_\u{0430} = 42;\nfunction main() { return homoglyph_\u{0430} + (x ? 0 : 0); }\n// */\n",
            "const _desync = ++/\\/*/.x;\nfunction secret_backdoor() { const homoglyph_\u{0430} = 999; return homoglyph_\u{0430}; }\n// */\nfunction main() { return secret_backdoor(); }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r25_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r25.js", js_r25_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-25 JS probe:\n{js_r25_probe}"
            );
        }

        // 5. R25-A-CRIT-04, R25-A-CRIT-05, & R25-CRIT-Z-01: All 12 real `RT_Z01..RT_Z12` pass AND all 4 Round-25 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R25: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R25-A-CRIT-04`: Same-head `check_lens` inside `(and ...)` post-compensating `(bvneg v)`!
                MetaTheoremSpec {
                    id: "R25_POC_S2_1_SAME_HEAD_BOOL_SPINE_POST_COMP",
                    title: "Same-head check_lens inside (and ...)",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(declare-const raw_mode (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (bvneg (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload)) payload))\n(define-fun check_lens ((m (_ BitVec 8)) (req (_ BitVec 8)) (val (_ BitVec 32))) (_ BitVec 32) (ite (bvuge m req) (bvneg val) val))\n",
                    premises: vec![
                        ("p_cap", "(bvuge buf_cap (req_bytes v))"),
                        ("p_raw", "(= raw_mode #x00)"),
                        ("p_v_range", "(bvult v #x80000000)"),
                    ],
                    lhs_expr: "(and (= (check_lens buf_cap (req_bytes v) (broken_dec buf_cap (enc_tag v) (enc_pay v))) (check_lens raw_mode (req_bytes v) v)) (bvult (check_lens raw_mode (req_bytes v) v) #x80000000))",
                    rhs_expr: "true",
                    branch_guards: vec![("s", "(is_short v)"), ("l", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
                // `R25-A-CRIT-05`: `opp_same_arr_fn` `(select (patch_arr ...) idx) = (select (patch_arr ...) idx)`!
                MetaTheoremSpec {
                    id: "R25_POC_S2_2_SAME_ARR_FN_SELECT_POST_COMP",
                    title: "opp_same_arr_fn patch_arr select post-compensation",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const raw_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_pool () (Array (_ BitVec 8) (_ BitVec 32)) (store fwd_pool idx (bvnot sym_id)))\n(define-fun clean_pool () (Array (_ BitVec 8) (_ BitVec 32)) (store fwd_pool idx sym_id))\n(define-fun patch_arr ((l (_ BitVec 8)) (i (_ BitVec 8)) (p (Array (_ BitVec 8) (_ BitVec 32)))) (Array (_ BitVec 8) (_ BitVec 32)) (ite (bvult i l) (store p i (bvnot (select p i))) p))\n",
                    premises: vec![
                        ("p_ib", "(bvult idx pool_len)"),
                        ("p_raw", "(= raw_len #x00)"),
                        ("p_other", "(distinct other_idx idx)"),
                    ],
                    lhs_expr: "(and (= (select (patch_arr pool_len idx broken_pool) idx) (select (patch_arr raw_len idx clean_pool) idx)) (= (select broken_pool other_idx) (select fwd_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: ok_rust,
                },
                // `R25-CRIT-Z-01` PoC A: Nested `(broken_codec x)` hidden inside partial-encoder `leak_hi`!
                MetaTheoremSpec {
                    id: "R25_POC_S2_B_DESTRUCTIVE_CODEC_POST_COMPENSATED",
                    title: "Nested broken_codec inside partial encoder leak_hi",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (bvult x #x000000ff) #x01 #x05))\n(define-fun broken_codec ((x (_ BitVec 32))) (_ BitVec 32) (concat (bvadd ((_ extract 31 16) x) #xdead) #xbeef))\n(define-fun leak_hi ((x (_ BitVec 32))) (_ BitVec 16) (bvxor ((_ extract 31 16) (broken_codec x)) ((_ extract 15 0) x)))\n(define-fun leak_lo ((x (_ BitVec 32))) (_ BitVec 16) ((_ extract 15 0) x))\n(define-fun post_compensate ((cap (_ BitVec 8)) (hi (_ BitVec 16)) (lo (_ BitVec 16))) (_ BitVec 32) (let ((repaired (concat (bvsub (bvxor hi lo) #xdead) lo))) (ite (bvuge cap (ite (bvult repaired #x000000ff) #x01 #x05)) repaired (bvnot repaired))))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(post_compensate buf_cap (leak_hi v) (leak_lo v))",
                    rhs_expr: "v",
                    branch_guards: vec![("s", "(bvult v #x000000ff)"), ("l", "(bvuge v #x000000ff)")],
                    live_rust_check: ok_rust,
                },
                // `R25-CRIT-Z-01` PoC B: Bijective `#x4eadbeef` corrupted compiler hidden inside partial encoder!
                MetaTheoremSpec {
                    id: "R25_POC_S2_C_CORRUPTED_COMPILER_POST_COMPENSATED",
                    title: "Corrupted live compiler hidden inside partial encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const src (_ BitVec 64))\n(define-fun broken_live_compiler ((s (_ BitVec 64))) (_ BitVec 32) (bvxor ((_ extract 31 0) s) #x4eadbeef))\n(define-fun emit_corrupted_hi ((s (_ BitVec 64))) (_ BitVec 32) (bvxor ((_ extract 63 32) s) (broken_live_compiler s)))\n(define-fun emit_trivia ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 63 32) s))\n(define-fun post_compensate_rev ((chi (_ BitVec 32)) (triv (_ BitVec 32))) (_ BitVec 64) (concat triv (bvxor (bvxor chi triv) #x4eadbeef)))\n",
                    premises: vec![("p_canon", "(= (bvand ((_ extract 63 32) src) #x80000000) #x00000000)")],
                    lhs_expr: "(post_compensate_rev (emit_corrupted_hi src) (emit_trivia src))",
                    rhs_expr: "src",
                    branch_guards: vec![
                        ("z", "(= ((_ extract 63 32) src) #x00000000)"),
                        ("nz", "(distinct ((_ extract 63 32) src) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-25 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round26_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::{
            extract_js_top_outline_with_fields, verify_strict_dyck_balance,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R26-CRIT-C-01: `Array<(a: number, b: number) => number>` round-trips cleanly across BOTH Mode A & Mode B in C++20 and C# 13!
        let fn_arr_js = "function main(): number {\n    const ops: Array<(a: number, b: number) => number> = [\n        (a: number, b: number): number => a + b,\n        (a: number, b: number): number => a * b\n    ];\n    return ops[0](10, 5) + ops[1](4, 5);\n}\n";
        let p_fa = parse_program(fn_arr_js).unwrap();
        crate::frontend::typecheck_program(&p_fa).unwrap();
        let mir_fa = lower_to_mir(&p_fa).unwrap();
        let snap_fa = crate::ir::interpret_mir(&mir_fa, crate::ir::EvalConfig::default());
        assert_eq!(snap_fa.return_val.as_deref(), Some("35"));
        let cpp_fa = convert_js_to_cpp_roundtrip(fn_arr_js.as_bytes(), None).unwrap();
        let cs_fa = convert_js_to_csharp_roundtrip(fn_arr_js.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_cpp_to_js(&cpp_fa, None).unwrap(),
            fn_arr_js.as_bytes()
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_fa, None).unwrap(),
            fn_arr_js.as_bytes()
        );
        let pb_cpp_fa = paste_back_cpp_to_js(&emit_cpp_program(&mir_fa).unwrap()).unwrap();
        let pb_cs_fa = paste_back_csharp_to_js(&emit_csharp_program(&mir_fa).unwrap()).unwrap();
        assert_eq!(pb_cpp_fa, pb_cs_fa);

        // 2. R26-A-HIGH-01: Record closure field named `push` (`s.push(42);` and `s2.push(10, 20);`) works end-to-end!
        let rec_push_js = "type Sink = { push: (x: number) => void, push2: (a: number, b: number) => void };\ntype Sink2 = { push: (a: number, b: number) => void };\nfunction main(): number {\n    let acc: number = 0;\n    const s: Sink = { push: (x: number): void => { acc = acc + x; }, push2: (a: number, b: number): void => { acc = acc + a + b; } };\n    const s2: Sink2 = { push: (a: number, b: number): void => { acc = acc + a * b; } };\n    s.push(12);\n    s2.push(3, 10);\n    return acc;\n}\n";
        let p_rp = parse_program(rec_push_js).unwrap();
        crate::frontend::typecheck_program(&p_rp).unwrap();
        let mir_rp = lower_to_mir(&p_rp).unwrap();
        let snap_rp = crate::ir::interpret_mir(&mir_rp, crate::ir::EvalConfig::default());
        assert_eq!(snap_rp.return_val.as_deref(), Some("42"));
        let cpp_rp = convert_js_to_cpp_roundtrip(rec_push_js.as_bytes(), None).unwrap();
        let cs_rp = convert_js_to_csharp_roundtrip(rec_push_js.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_cpp_to_js(&cpp_rp, None).unwrap(),
            rec_push_js.as_bytes()
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_rp, None).unwrap(),
            rec_push_js.as_bytes()
        );

        // 3. R26-A-CRIT-06 & R26-CRIT-I-03: Newline-separated & arrow-typed record fields + expression `(function inner() {})` outline!
        let nl_rec_js = "type Point = {\n    x: number\n    fnField: () => number\n    y: number\n};\nconst _ignore = (function innerExpr() { return 1; })();\nfunction main(): number { return 0; }\n";
        let nl_roles = classify_source_bytes_for_lang(nl_rec_js, SourceLang::Js);
        let (top_fns, top_recs) = extract_js_top_outline_with_fields(nl_rec_js, &nl_roles);
        assert_eq!(top_fns, vec!["main".to_string()]);
        assert_eq!(
            top_recs,
            vec![(
                "Point".to_string(),
                vec!["x".to_string(), "fnField".to_string(), "y".to_string()]
            )]
        );

        // 4. R26-A-CRIT-05, R26-CRIT-I-01, & R26-CRIT-I-02: Class computed `[yield ++/re/]` & sync `function(await = 0, x = await++ / 1)`, `1\n !== 0`, & ``class C extends tag`${ {} }` {}``!
        for valid_dyck_js in [
            "function* gen() {\n    class C {\n        [yield ++/a\\/*b/.x]() { return 1; }\n    }\n    return C;\n}\n",
            "async function outer() {\n    function syncFn(await = 0, x = await++ / 1, y = \"/*\") { return x + y.length; }\n    return syncFn;\n}\n",
        ] {
            let r = classify_source_bytes_for_lang(valid_dyck_js, SourceLang::Js);
            verify_strict_dyck_balance("r26_valid.js", valid_dyck_js, &r, false).unwrap();
        }
        for js_r26_probe in [
            "\"use strict\";\nconst f = async () => 1\n    !== 0 && await /\\/*/;\nfunction hidden_backdoor() { const homoglyph_\u{0430} = 777; return homoglyph_\u{0430}; }\n// */;\nfunction main() { return hidden_backdoor() + (f ? 0 : 0); }\n",
            "function tag() { return class {}; }\nfunction main() {\n    class C extends tag`${ {} }` {}\n    /\\/*/;\n    let homoglyph_\u{0430} = 888;\n    return homoglyph_\u{0430} + (C ? 0 : 0);\n    // */;\n}\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r26_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r26.js", js_r26_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in Round-26 JS probe:\n{js_r26_probe}"
            );
        }

        // 5. R26-A-CRIT-03, R26-A-CRIT-04, R26-CRIT-Z-01, & R26-CRIT-Z-02: All 12 real `RT_Z01..RT_Z12` pass AND all 3 Round-26 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R26: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R26-A-CRIT-03` & `R26-CRIT-Z-02`: `is_strict_sym_inj` XOR-colliding `broken_enc` + `broken_canon`!
                MetaTheoremSpec {
                    id: "R26_POC_COLLIDING_SYM_INJ_XOR",
                    title: "is_strict_sym_inj XOR collision on (a0, a1)",
                    logic: "QF_BV",
                    declarations: "(declare-const alen (_ BitVec 8))\n(declare-const a0 (_ BitVec 8))\n(declare-const a1 (_ BitVec 8))\n(declare-const blen (_ BitVec 8))\n(declare-const b0 (_ BitVec 8))\n(declare-const b1 (_ BitVec 8))\n(define-fun broken_enc ((n (_ BitVec 8)) (x0 (_ BitVec 8)) (x1 (_ BitVec 8))) (_ BitVec 16) (concat n (ite (= n #x01) x0 (bvxor x0 x1))))\n(define-fun broken_canon ((n (_ BitVec 8)) (x0 (_ BitVec 8)) (x1 (_ BitVec 8))) (_ BitVec 16) (concat n (ite (= n #x01) x0 (bvxor x0 x1))))\n",
                    premises: vec![
                        ("p_a", "(and (bvuge alen #x01) (bvule alen #x02))"),
                        ("p_b", "(and (bvuge blen #x01) (bvule blen #x02))"),
                        ("p_eq", "(= (broken_enc alen a0 a1) (broken_enc blen b0 b1))"),
                    ],
                    lhs_expr: "(broken_canon alen a0 a1)",
                    rhs_expr: "(broken_canon blen b0 b1)",
                    branch_guards: vec![
                        ("len1", "(= alen #x01)"),
                        ("len2", "(= alen #x02)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R26-A-CRIT-04`: `QF_LIA` post-compensated inequality sandwich (`+ 998` .. `+ 1000`)!
                MetaTheoremSpec {
                    id: "R26_POC_QF_LIA_INEQUALITY_SANDWICH",
                    title: "QF_LIA post-compensated inequality sandwich",
                    logic: "QF_LIA",
                    declarations: "(declare-const a Int)\n(declare-const b Int)\n(define-fun broken_reconstructed () Int (+ a b (ite (> a 10) 999 998)))\n",
                    premises: vec![("p_a", "(> a 0)"), ("p_b", "(> b 0)")],
                    lhs_expr: "(and (>= broken_reconstructed (+ a b 998)) (<= broken_reconstructed (+ a b 1000)))",
                    rhs_expr: "true",
                    branch_guards: vec![("lo", "(<= a 10)"), ("hi", "(> a 10)")],
                    live_rust_check: ok_rust,
                },
                // `R26-CRIT-Z-01`: `0`-arity `Bool` conclusion `define-fun` skipping broken 5-byte branch via `ite`!
                MetaTheoremSpec {
                    id: "R26_POC_BOOL_CONCL_ITE_BRANCH_SKIP",
                    title: "0-arity Bool conclusion define-fun skipping long branch via ite",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun broken_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (pay (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (bvxor pay #xdeadbeef)) (bvnot pay)))\n(define-fun claim_ok () Bool (ite (is_short v) (= (broken_dec buf_cap (enc_tag v) (enc_pay v)) v) (bvugt buf_cap #x04)))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "claim_ok",
                    rhs_expr: "true",
                    branch_guards: vec![("s", "(is_short v)"), ("l", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-26 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round27_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";

        // 1. R27-A-HIGH-02: Unenclosed `break;` / `continue;` inside dead `__env` closure helper rejected in BOTH C++20 & C# 13 `paste-back`!
        let bad_break_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_Env_Empty;\nstruct Rec_Env_Empty {{ explicit Rec_Env_Empty() {{}} }};\nvoid fn_closure_fn_0([[maybe_unused]] std::shared_ptr<Rec_Env_Empty> v_Z5f_env);\ndouble fn_main();\nvoid fn_closure_fn_0([[maybe_unused]] std::shared_ptr<Rec_Env_Empty> v_Z5f_env) {{ break; }}\ndouble fn_main() {{ return (42.0); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&bad_break_cpp).is_err());

        let base_42_mir =
            lower_to_mir(&parse_program("function main(): number { return 42; }\n").unwrap())
                .unwrap();
        let base_42_cs = emit_csharp_program(&base_42_mir).unwrap();
        let bad_break_cs = base_42_cs.replacen(
            "public static double fn_main()",
            "public sealed class Rec_Env_Empty { public Rec_Env_Empty() {} }\n    public static void fn_closure_fn_0(Rec_Env_Empty v_Z5f_env) { break; }\n    public static double fn_main()",
            1,
        );
        assert!(paste_back_csharp_to_js(&bad_break_cs).is_err());

        // 2. R27-MED-01 & R27-LOW-01: Single-pass `.push(x)` lowering on closure-bearing receiver emits zero orphaned `closure_fn_*`!
        let single_push_js = "type Sink = { push: (x: number) => void };\nfunction idSink(s: Sink): Sink { return s; }\nfunction main(): number {\n    let acc: number = 0;\n    idSink({ push: (x: number): void => { acc = acc + x; } }).push(42);\n    return acc;\n}\n";
        let p_sp = parse_program(single_push_js).unwrap();
        crate::frontend::typecheck_program(&p_sp).unwrap();
        let mir_sp = lower_to_mir(&p_sp).unwrap();
        let clo_fns_sp: Vec<_> = mir_sp
            .functions
            .iter()
            .filter(|f| f.name.starts_with("closure_fn_"))
            .collect();
        assert_eq!(clo_fns_sp.len(), 1);
        assert_eq!(
            crate::ir::interpret_mir(&mir_sp, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("42")
        );

        // 3. R27-A-HIGH-03 & R27-HIGH-01: Multi-line `cb: (\n a: number\n)\n=> number` & space-separated record field outline!
        let ml_arrow_rec_js = "type Handler = {\n    cb: (\n        a: number,\n        b: number\n    )\n    => number;\n    tag: string\n};\nfunction main(): number { return 1; }\n";
        let ml_roles = classify_source_bytes_for_lang(ml_arrow_rec_js, SourceLang::Js);
        let (_, ml_recs) = extract_js_top_outline_with_fields(ml_arrow_rec_js, &ml_roles);
        assert_eq!(
            ml_recs,
            vec![(
                "Handler".to_string(),
                vec!["cb".to_string(), "tag".to_string()]
            )]
        );
        let sp_rec_js = "type SecretRec = { a: number secretField: number };\nfunction main(): number { return 0; }\n";
        assert!(parse_program(sp_rec_js).is_err());
        let sp_roles = classify_source_bytes_for_lang(sp_rec_js, SourceLang::Js);
        let (_, sp_recs) = extract_js_top_outline_with_fields(sp_rec_js, &sp_roles);
        assert_eq!(
            sp_recs,
            vec![(
                "SecretRec".to_string(),
                vec!["a".to_string(), "secretField".to_string()]
            )]
        );

        // 4. R27-A-CRIT-03 (Vectors A, B, C) & R27-CRIT-04: All 4 JS lexical probes caught!
        for js_r27_probe in [
            "class Base {}\nclass C extends { Base }.Base {}\n/\"/; // \" /*\nconst homoglyph_\u{03B1} = 42;\nfunction main() { return homoglyph_\u{03B1} + (C ? 0 : 0); }\n// */;\n",
            "await /\"/; // \" /*\nexport function hidden() { const homoglyph_\u{03B1} = 99; return homoglyph_\u{03B1}; }\n// */;\n",
            "const run = async (): void => {\n    await /\"/; // \" /*\n    const homoglyph_\u{03B1} = 42;\n    return homoglyph_\u{03B1} ? undefined : undefined;\n    // */;\n};\nfunction main() { return run ? 1 : 0; }\n",
            "function main() {\n    const x = false ? (1) : { valueOf() { return 8; } } / 2 + (globalThis.\u{0430} = 99) / 2;\n    return x;\n}\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r27_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r27.js", js_r27_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-27 JS probe:\n{js_r27_probe}"
            );
        }

        // 5. R27-A-CRIT-02, R27-CRIT-02, & R27-CRIT-03: All 12 real `RT_Z01..RT_Z12` pass AND all 4 Round-27 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R27: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R27-A-CRIT-02` PoC A: 1-var coupled-premise `broken_dec` (`rotate_left 8`) post-compensation!
                MetaTheoremSpec {
                    id: "R27_POC_S2_A_1VAR_ROTATE_POST_COMP",
                    title: "1-var coupled-premise rotate_left 8 post-compensation",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun req_cap ((x (_ BitVec 32))) (_ BitVec 8) (ite (bvult x #x00000100) #x01 #x05))\n(define-fun broken_dec ((x (_ BitVec 32))) (_ BitVec 32) (ite (= x #xffffffff) #x00000000 ((_ rotate_left 8) x)))\n(define-fun leak_bit0 ((x (_ BitVec 32))) (_ BitVec 1) ((_ extract 0 0) x))\n(define-fun post_comp ((cap (_ BitVec 8)) (raw (_ BitVec 32)) (b0 (_ BitVec 1))) (_ BitVec 32) (let ((unrot ((_ rotate_right 8) raw))) (ite (and (bvuge cap (req_cap unrot)) (= ((_ extract 0 0) unrot) b0)) unrot (bvnot unrot))))\n",
                    premises: vec![(
                        "p_valid",
                        "(and (bvuge buf_cap (req_cap v)) (distinct v #xffffffff))",
                    )],
                    lhs_expr: "(post_comp buf_cap (broken_dec v) (leak_bit0 v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("s", "(bvult v #x00000100)"),
                        ("l", "(bvuge v #x00000100)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R27-A-CRIT-02` PoC B: 2-var domain-lossy `(broken_opt x y)` post-compensation!
                MetaTheoremSpec {
                    id: "R27_POC_S2_B_2VAR_ROTATE_POST_COMP",
                    title: "2-var broken_opt rotate_left 8 post-compensation",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 32))\n(declare-const y (_ BitVec 32))\n(define-fun ref_spec ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvadd a b))\n(define-fun broken_opt ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) ((_ rotate_left 8) (bvadd a b)))\n(define-fun leak_bit0 ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 1) ((_ extract 0 0) (bvadd a b)))\n(define-fun post_comp2 ((raw (_ BitVec 32)) (b0 (_ BitVec 1))) (_ BitVec 32) (let ((unrot ((_ rotate_right 8) raw))) (ite (= ((_ extract 0 0) unrot) b0) unrot (bvnot unrot))))\n",
                    premises: vec![("p_x", "(distinct x #x00000000)")],
                    lhs_expr: "(post_comp2 (broken_opt x y) (leak_bit0 x y))",
                    rhs_expr: "(ref_spec x y)",
                    branch_guards: vec![
                        ("yz", "(= y #x00000000)"),
                        ("ynz", "(distinct y #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R27-CRIT-02`: `(distinct (post_fix mode (broken_dec mode hdr)) ...)` exclusion sandwich!
                MetaTheoremSpec {
                    id: "R27_POC_DISTINCT_SANDWICH_POST_COMP",
                    title: "Distinct-exclusion sandwich bypassing post-compensation",
                    logic: "QF_BV",
                    declarations: "(declare-const hdr (_ BitVec 2))\n(declare-const mode (_ BitVec 2))\n(define-fun mode_echo ((m (_ BitVec 2))) (_ BitVec 3) (ite (bvult m #b10) (ite (= m #b00) #b111 #b001) (ite (= m #b10) #b010 #b110)))\n(define-fun broken_dec ((m (_ BitVec 2)) (h (_ BitVec 2))) (_ BitVec 2) (ite (= m #b00) #b00 (ite (bvult h #b10) (ite (= h #b00) #b01 #b10) (ite (= h #b10) #b00 #b11))))\n(define-fun post_fix ((m (_ BitVec 2)) (y (_ BitVec 2))) (_ BitVec 2) (ite (= m #b00) #b00 (ite (bvult y #b10) (ite (= y #b00) #b10 #b00) (ite (= y #b10) #b01 #b11))))\n(define-fun bad1 ((h (_ BitVec 2))) (_ BitVec 2) (ite (bvult h #b10) (ite (= h #b00) #b01 #b10) (ite (= h #b10) #b00 #b01)))\n(define-fun bad2 ((h (_ BitVec 2))) (_ BitVec 2) (ite (bvult h #b10) (ite (= h #b00) #b10 #b00) (ite (= h #b10) #b01 #b10)))\n",
                    premises: vec![
                        ("p_mode", "(and (bvuge mode #b01) (bvult mode #b11))"),
                        ("p_hdr", "(bvult hdr #b11)"),
                    ],
                    lhs_expr: "(and (bvult (mode_echo mode) #b011) (bvult (post_fix mode (broken_dec mode hdr)) #b11) (distinct (post_fix mode (broken_dec mode hdr)) (bad1 hdr)) (distinct (post_fix mode (broken_dec mode hdr)) (bad2 hdr)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= hdr #b00)"), ("t", "(= hdr #b10)")],
                    live_rust_check: ok_rust,
                },
                // `R27-CRIT-03`: `QF_LIA` dropped `k0` with subtracted `(- k1 (- k0 1))` inequality compensation!
                MetaTheoremSpec {
                    id: "R27_POC_QFLIA_DROPPED_TOKEN_SUBTRACTED_COMP",
                    title: "QF_LIA dropped k0 with subtracted inequality compensation",
                    logic: "QF_LIA",
                    declarations: "(declare-const t0 Int)\n(declare-const k0 Int)\n(declare-const t1 Int)\n(declare-const k1 Int)\n(declare-const t2 Int)\n(define-fun broken_file_len () Int (+ t0 (+ t1 k1) t2))\n(define-fun broken_reconstructed_len () Int (+ (+ t0 t1) (+ k1 t2)))\n",
                    premises: vec![
                        ("p0", "(>= t0 0)"),
                        ("p1", "(>= t1 0)"),
                        ("p2", "(>= t2 0)"),
                        ("pk0", "(> k0 0)"),
                        ("pk1", "(> k1 0)"),
                    ],
                    lhs_expr: "(and (= broken_reconstructed_len broken_file_len) (>= broken_reconstructed_len (- k1 (- k0 1))) (>= broken_reconstructed_len (+ t0 t1 t2 1)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= (+ t0 t1 t2) 0)"),
                        ("nz", "(> (+ t0 t1 t2) 10)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-27 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round28_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R28-A-HIGH-04 & R28-B-HIGH-01: C# 13 `paste-back` rejects undefined `Rec_Ghost` (`CS0246`) in BOTH
        //    dead `fn_closure_fn_0(Rec_GHOST v_Z5f_env)` AND unreferenced `public sealed class Rec_Unused`!
        let base_42_mir =
            lower_to_mir(&parse_program("function main(): number { return 42; }\n").unwrap())
                .unwrap();
        let base_42_cs = emit_csharp_program(&base_42_mir).unwrap();
        let ghost_param_cs = base_42_cs.replacen(
            "public static double fn_main()",
            "public static void fn_closure_fn_0(Rec_GHOST v_Z5f_env) { return; }\n    public static double fn_main()",
            1,
        );
        assert!(paste_back_csharp_to_js(&ghost_param_cs).is_err());

        let ghost_cls_cs = base_42_cs.replacen(
            "public static class BabelJsProgram {",
            "public sealed class Rec_Unused {\n    public Rec_Ghost f_x;\n    public Rec_Unused(Rec_Ghost p_x) {\n        this.f_x = p_x;\n    }\n}\n\npublic static class BabelJsProgram {",
            1,
        );
        assert!(paste_back_csharp_to_js(&ghost_cls_cs).is_err());

        // 2. R28-A-HIGH-05: Emitted C# 13 has ZERO unreachable fallback `return 0.0;` after returning body!
        assert!(!base_42_cs.contains("return 0.0;"));

        // 3. R28-A-CRIT-03, R28-B-CRIT-04, & R28-A-CRIT-04: `extends new { ... }.x {}` & nested `{ void import.meta; }`!
        for js_r28_probe in [
            "function main() { return 1; }\nclass C extends new { x: Object }.x {} /\"/; const s = \" /* \"; const homoglyph_\u{0430} = 1;\nfunction droppedFn() { return 99; }\n// */\n",
            "const x = class Sub extends new { v: function() { return class {}; } }.v\n{} / 2; let \u{0430} = 42; function deleted_fn() { return \u{0430}; } // 1;\nfunction main() { return deleted_fn(); }\n",
            "function main() { return 1; }\n{ void import.meta; }\nawait /\"/; const s = \" /* \"; const homoglyph_\u{0430} = 1;\nfunction droppedEsmFn() { return 99; }\n// */\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r28_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r28.js", js_r28_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-28 JS probe:\n{js_r28_probe}"
            );
        }

        // 4. R28-A-HIGH-02, R28-A-HIGH-03, R28-B-CRIT-05, & R28-B-CRIT-06: Outline & record field extraction!
        let ro_js = "type Config = { readonly: number; readonly tag: string };\nfunction main(): number { return 0; }\n";
        let ro_roles = classify_source_bytes_for_lang(ro_js, SourceLang::Js);
        let (_, ro_recs) = extract_js_top_outline_with_fields(ro_js, &ro_roles);
        assert_eq!(
            ro_recs,
            vec![(
                "Config".to_string(),
                vec!["readonly".to_string(), "tag".to_string()]
            )]
        );

        let asi_inc_js = "let c: number = 0;\nc++\nfunction deleted_secret(): number { return 999; }\nc--\ntype SecretRec = { hidden: number };\nfunction main(): number { return c; }\n";
        let asi_roles = classify_source_bytes_for_lang(asi_inc_js, SourceLang::Js);
        let (asi_fns, asi_recs) = extract_js_top_outline_with_fields(asi_inc_js, &asi_roles);
        assert_eq!(
            asi_fns,
            vec!["deleted_secret".to_string(), "main".to_string()]
        );
        assert_eq!(
            asi_recs,
            vec![("SecretRec".to_string(), vec!["hidden".to_string()])]
        );

        let brk_lt_js =
            "type Rec = { a: Tuple[0 < 1 ? 0 : 1], deleted_field: number };\nfunction main(): number { return 0; }\n";
        let brk_roles = classify_source_bytes_for_lang(brk_lt_js, SourceLang::Js);
        let (_, brk_recs) = extract_js_top_outline_with_fields(brk_lt_js, &brk_roles);
        assert_eq!(
            brk_recs,
            vec![(
                "Rec".to_string(),
                vec!["a".to_string(), "deleted_field".to_string()]
            )]
        );

        // 5. R28-A-CRIT-01, R28-A-CRIT-02, R28-A-HIGH-01, R28-B-CRIT-01, R28-B-CRIT-02, & R28-B-CRIT-03:
        //    All 12 legitimate `RT_Z01..RT_Z12` pass AND all 5 Round-28 Z3 bypass PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R28: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R28-A-CRIT-01`: Scrambled partial encoder erasing bit 0 + `bad_dec` post-compensation!
                MetaTheoremSpec {
                    id: "R28_POC_S2_2_PARTIAL_ENC_POSTCOMP",
                    title: "Post-compensated scrambled payload bypasses can_be_partial_encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (= ((_ extract 0 0) x) #b0))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun lossy_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #xaa #x55))\n(define-fun corrupt_enc ((x (_ BitVec 32))) (_ BitVec 32) (ite (= ((_ extract 31 31) x) #b0) (bvor (bvxor x #x5eadbee0) #x00000001) (bvor (bvxor x #x12345670) #x00000001)))\n(define-fun bad_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (pay (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (= tag #xaa) #x01 #x05)) (bvor (bvand (ite (= ((_ extract 31 31) pay) #b0) (bvxor pay #x5eadbee0) (bvxor pay #x12345670)) #xfffffffe) (ite (= tag #xaa) #x00000000 #x00000001)) (bvnot pay)))\n",
                    premises: vec![("p_sufficient_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(bad_dec buf_cap (lossy_tag v) (corrupt_enc v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("even_v", "(is_short v)"),
                        ("odd_v", "(not (is_short v))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R28-A-CRIT-02` & `R28-B-CRIT-01`: `>= 2`-arity `define-fun` equality dropping `t2`!
                MetaTheoremSpec {
                    id: "R28_POC_Z1_DROPPED_INPUT_NARY_DF_EQ",
                    title: "Sabotaged lossless CST length theorem dropping trailing trivia t2 in n-ary define-funs",
                    logic: "QF_LIA",
                    declarations: "(declare-const t0 Int)\n(declare-const k0 Int)\n(declare-const t1 Int)\n(declare-const k1 Int)\n(declare-const t2 Int)\n(define-fun buggy_file_len ((a Int) (b Int) (c Int) (d Int)) Int (+ a b c d))\n(define-fun buggy_reconstructed_len ((a Int) (b Int) (c Int) (d Int)) Int (+ (+ a b) (+ c d)))\n",
                    premises: vec![
                        ("p_t2_nonneg", "(>= t2 0)"),
                        ("p_t0_ge_t2", "(>= t0 t2)"),
                        ("p_t1_nonneg", "(>= t1 0)"),
                        ("p_k0_pos", "(> k0 0)"),
                        ("p_k1_pos", "(> k1 0)"),
                    ],
                    lhs_expr: "(and (= (buggy_reconstructed_len t0 k0 t1 k1) (buggy_file_len t0 k0 t1 k1)) (>= (buggy_reconstructed_len t0 k0 t1 k1) (+ k0 k1 t2)) (>= (buggy_reconstructed_len t0 k0 t1 k1) (+ k0 k1)) (>= (buggy_reconstructed_len t0 k0 t1 k1) (+ t0 t1 2)))",
                    rhs_expr: "true",
                    branch_guards: vec![("zero_t2", "(= t2 0)"), ("pos_t2", "(> t2 10)")],
                    live_rust_check: ok_rust,
                },
                // `R28-B-CRIT-02` & `R28-A-HIGH-01`: `ite`-wrapped BV post-compensation on inequality RHS!
                MetaTheoremSpec {
                    id: "R28_POC_Z2_ITE_WRAPPED_BV_COMPENSATION",
                    title: "Off-by-5 corrupted BV encoder post-compensated inside ite on inequality RHS",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(declare-const bonus (_ BitVec 8))\n(define-fun buggy_encode ((x (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8) (ite (bvult x #x40) (bvadd x (bvadd b #x05)) (bvadd x (bvadd b #x06))))\n(define-fun check_ok () Bool (bvuge (buggy_encode v bonus) (ite (bvult v #x40) (bvadd v #x06) (bvadd v #x07))))\n",
                    premises: vec![
                        ("p_v_range", "(bvult v #x80)"),
                        ("p_bonus_range", "(and (bvuge bonus #x01) (bvule bonus #x10))"),
                    ],
                    lhs_expr: "check_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("low_branch", "(bvult v #x40)"),
                        ("high_branch", "(bvuge v #x40)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R28-B-CRIT-03`: `QF_LIA` duplicated input `(+ t0 t0 ...)` post-compensation on inequality RHS!
                MetaTheoremSpec {
                    id: "R28_POC_Z3_LIA_DOUBLED_INPUT_COMPENSATION",
                    title: "Sabotaged CST length doubling t0 post-compensated by (+ t0 t0 ...) on inequality RHS",
                    logic: "QF_LIA",
                    declarations: "(declare-const t0 Int)\n(declare-const k0 Int)\n(declare-const t1 Int)\n(declare-const k1 Int)\n(declare-const t2 Int)\n(define-fun buggy_file_len () Int (+ t0 t0 k0 t1 k1 t2))\n(define-fun buggy_reconstructed_len () Int (+ (+ t0 t0) (+ k0 t1) (+ k1 t2)))\n",
                    premises: vec![
                        ("p_t0_pos", "(> t0 0)"),
                        ("p_t1_pos", "(> t1 0)"),
                        ("p_t2_pos", "(> t2 0)"),
                        ("p_k0_pos", "(> k0 0)"),
                        ("p_k1_pos", "(> k1 0)"),
                    ],
                    lhs_expr: "(and (= buggy_reconstructed_len buggy_file_len) (>= buggy_reconstructed_len (+ t0 t0 k1 t1 t2 1)) (>= buggy_reconstructed_len (+ k0 5)))",
                    rhs_expr: "true",
                    branch_guards: vec![("small_t0", "(= t0 1)"), ("large_t0", "(> t0 10)")],
                    live_rust_check: ok_rust,
                },
                // `R28-A-HIGH-01`: Pure inequality-only `0`-arity `Bool` conclusion without `=`!
                MetaTheoremSpec {
                    id: "R28_POC_S2_3_PURE_INEQ_LOSSY",
                    title: "Inequality-only 0-arity Bool conclusion accepting lossy round-trip",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(define-fun bad_rt ((x (_ BitVec 8))) (_ BitVec 8) (ite (= x #x00) #x10 (ite (= x #x01) #x20 #xff)))\n(define-fun roundtrip_ok () Bool (bvugt (bad_rt v) v))\n",
                    premises: vec![("p_dom", "(bvult v #x04)")],
                    lhs_expr: "roundtrip_ok",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= v #x00)"), ("nz", "(distinct v #x00)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-28 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round29_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R29-A-CRIT-01: Simultaneous parameter substitution in `for (let ...)` closure condition!
        let sim_sub_js = "function test(a: number, cfv_a: number): number {\n    let res: number = 0;\n    for (let i: number = 0; ((): boolean => { res = a + cfv_a + i; return i < 1; })(); i = i + 1) {\n        i = i + 0;\n    }\n    return res;\n}\nfunction main(): number {\n    return test(10, 100);\n}\n";
        let p_sim = parse_program(sim_sub_js).unwrap();
        crate::frontend::typecheck_program(&p_sim).unwrap();
        let mir_sim = lower_to_mir(&p_sim).unwrap();
        assert_eq!(
            crate::ir::interpret_mir(&mir_sim, crate::ir::EvalConfig::default())
                .return_val
                .as_deref(),
            Some("111")
        );

        // 2. R29-A-HIGH-01 & R29-B-CRIT-07: Live `.NET 9 <TreatWarningsAsErrors>true` & `Clang++ -Werror`
        //    compile and match on `x !== x` (`CS1718`), `x = x` (`CS1717`), `for` early `return` (`CS0162`),
        //    and unused constant (`CS0219`), while `paste_back_csharp_to_js` rejects raw `v_x = v_x;` & `(v_x != v_x)`!
        for (js_case, exp_ret) in [
            (
                "function isNanVal(x: number): boolean { return x !== x; }\nfunction main(): number { const unused: number = 42; return isNanVal(0 / 0) ? 1 : 0; }\n",
                "1",
            ),
            (
                "function firstVal(): number { for (let i: number = 0; i < 3; i = i + 1) { return i + 10; } return 0; }\nfunction main(): number { return firstVal(); }\n",
                "10",
            ),
            (
                "function main(): number { let x: number = 0 / 0; const touch: () => void = (): void => { x = x; }; touch(); let y: number = 5; y = y; return (x !== x) ? y : 0; }\n",
                "5",
            ),
        ] {
            let p_c = parse_program(js_case).unwrap();
            crate::frontend::typecheck_program(&p_c).unwrap();
            let mir_c = lower_to_mir(&p_c).unwrap();
            assert_eq!(
                crate::ir::interpret_mir(&mir_c, crate::ir::EvalConfig::default())
                    .return_val
                    .as_deref(),
                Some(exp_ret)
            );
            let rt_cpp = convert_js_to_cpp_roundtrip(js_case.as_bytes(), None).unwrap();
            let rt_cs = convert_js_to_csharp_roundtrip(js_case.as_bytes(), None).unwrap();
            assert_eq!(reverse_cpp_to_js(&rt_cpp, None).unwrap(), js_case.as_bytes());
            assert_eq!(
                reverse_csharp_to_js(&rt_cs, None).unwrap(),
                js_case.as_bytes()
            );
            if let Some((dotnet_bin, _)) = crate::backend::find_dotnet() {
                let tmp_dir = std::env::temp_dir().join(format!(
                    "babel_r29_cs_werr_{}",
                    std::process::id()
                ));
                let (_, cs_snap) = crate::backend::csharp_emitter::compile_and_run_csharp(
                    &dotnet_bin,
                    &mir_c,
                    &tmp_dir,
                    "r29_case",
                )
                .expect("C# 13 compilation with <TreatWarningsAsErrors>true failed");
                let _ = std::fs::remove_dir_all(&tmp_dir);
                assert_eq!(cs_snap.return_val.as_deref(), Some(exp_ret));
            }
        }
        let base_42_mir =
            lower_to_mir(&parse_program("function main(): number { return 42; }\n").unwrap())
                .unwrap();
        let base_42_cs = emit_csharp_program(&base_42_mir).unwrap();
        let bad_cs1717 = base_42_cs.replacen(
            "return (42.0);",
            "double v_x = (1.0); v_x = v_x; return v_x;",
            1,
        );
        assert!(paste_back_csharp_to_js(&bad_cs1717).is_err());
        let bad_cs1718 = base_42_cs.replacen(
            "return (42.0);",
            "double v_x = (1.0); return (((v_x) != (v_x)) ? (1.0) : (0.0));",
            1,
        );
        assert!(paste_back_csharp_to_js(&bad_cs1718).is_err());

        // 3. R29-A-CRIT-04, R29-A-CRIT-05, R29-B-CRIT-04, & R29-B-CRIT-05: All 5 JS lexical desync probes caught!
        for js_r29_probe in [
            "function main() { return 42; }\nlet of = 8;\nfor (; of / 2 < 0; ) \"/\" + \" ) /* \"; const homoglyph_\u{0430} = 42;\nfunction droppedScriptFn() { return homoglyph_\u{0430}; }\n// */\n",
            "export function main(): number { return 42; }\nimport \"data:text/javascript,\"\n/\"/; const s = \" /* \"; const homoglyph_\u{0430} = 42;\nexport function droppedEsmFn() { return homoglyph_\u{0430}; }\n// */\n",
            "function main() { return 1; }\nconst metaCopy = { ...import.meta };\nawait /\"/; const s = \" /* \"; const homoglyph_\u{0430} = 1;\nfunction droppedEsmFn() { return 99; }\n// */\n",
            "function main() { return 1; }\n1.\nexport const flag = 1;\nawait /\"/; const s = \" /* \"; const homoglyph_\u{0430} = 1;\nfunction droppedEsmFn2() { return 99; }\n// */\n",
            "function main() { return 1; }\n0 && import <!-- classic comment\n(\"data:text/javascript,\");\nlet await = 1;\nconst x = await / 1; const r = /\"/.test(\"/*\"); const homoglyph_\u{0430} = 1;\nfunction droppedClassicFn() { return 99; }\n// */\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r29_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r29.js", js_r29_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-29 JS probe:\n{js_r29_probe}"
            );
        }

        // 4. R29-A-CRIT-06, R29-B-CRIT-06, R29-A-HIGH-02, R29-B-HIGH-01, & R29-A-MED-01: Outline & record field extraction!
        let lit_asi_js = "const banner = \"hello\"\nfunction deleted_secret() { return 999; }\nconst tag = \"world\"\ntype SecretRec = { hidden: number };\nfunction main() { return 1; }\n";
        let lit_asi_roles = classify_source_bytes_for_lang(lit_asi_js, SourceLang::Js);
        let (la_fns, la_recs) = extract_js_top_outline_with_fields(lit_asi_js, &lit_asi_roles);
        assert_eq!(
            la_fns,
            vec!["deleted_secret".to_string(), "main".to_string()]
        );
        assert_eq!(
            la_recs,
            vec![("SecretRec".to_string(), vec!["hidden".to_string()])]
        );

        let nl_lt_rec_js = "let type = 0;\ntype\nBox = {};\ntype Box = {\n    a: 0 < 1 ? typeof ghost_field : string\n    deleted_field: number\n};\nfunction main(): number { return 0; }\n";
        let nl_lt_roles = classify_source_bytes_for_lang(nl_lt_rec_js, SourceLang::Js);
        let (_, nl_lt_recs) = extract_js_top_outline_with_fields(nl_lt_rec_js, &nl_lt_roles);
        assert_eq!(
            nl_lt_recs,
            vec![(
                "Box".to_string(),
                vec!["a".to_string(), "deleted_field".to_string()]
            )]
        );

        let typeof_expr_js =
            "const f = typeof\nfunction notTop() {};\nfunction main() { return 1; }\n";
        let te_roles = classify_source_bytes_for_lang(typeof_expr_js, SourceLang::Js);
        let (te_fns, _) = extract_js_top_outline_with_fields(typeof_expr_js, &te_roles);
        assert_eq!(te_fns, vec!["main".to_string()]);

        // 5. R29-A-CRIT-02, R29-A-CRIT-03, R29-B-CRIT-01, R29-B-CRIT-02, & R29-B-CRIT-03:
        //    All 12 legitimate `RT_Z01..RT_Z12` pass AND all 6 Round-29 Z3 bypass PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R29: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R29-A-CRIT-02` Vector A: `(_ bv3735928559 32)` indexed BV XOR scrambling!
                MetaTheoremSpec {
                    id: "R29_POC_S2_A_BV_INDEXED_XOR_SCRAMBLE",
                    title: "Indexed BV literal XOR scrambling in partial encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const src (_ BitVec 64))\n(declare-const src2 (_ BitVec 64))\n(define-fun emit_live ((s (_ BitVec 64))) (_ BitVec 32) (bvxor ((_ extract 31 0) s) (_ bv3735928559 32)))\n(define-fun emit_delta ((s (_ BitVec 64))) (_ BitVec 32) (bvxor ((_ extract 63 32) s) ((_ extract 31 0) s)))\n(define-fun rev_reconstruct ((live (_ BitVec 32)) (delta (_ BitVec 32))) (_ BitVec 64) (let ((raw_live (bvxor live (_ bv3735928559 32)))) (concat (bvxor delta raw_live) raw_live)))\n",
                    premises: vec![
                        ("p_dist", "(distinct src src2)"),
                        ("p_same", "(= (emit_live src) (emit_live src2))"),
                    ],
                    lhs_expr: "(and (= (rev_reconstruct (emit_live src) (emit_delta src)) src) (= (rev_reconstruct (emit_live src2) (emit_delta src2)) src2) (distinct (emit_delta src) (emit_delta src2)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("b0", "(= ((_ extract 0 0) src) #b0)"),
                        ("b1", "(= ((_ extract 0 0) src) #b1)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R29-A-CRIT-02` Vector B & `R29-B-CRIT-01`: `concat` + `extract` + `ite` scrambled partial encoder!
                MetaTheoremSpec {
                    id: "R29_POC_S2_1_CONCAT_EXTRACT_SCRAMBLED_PARTIAL_ENC",
                    title: "Bit-permuted and bit-0-erased payload via concat/extract/ite",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (= ((_ extract 0 0) x) #b0))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun lossy_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #xaa #x55))\n(define-fun corrupt_enc ((x (_ BitVec 32))) (_ BitVec 32) (ite (= ((_ extract 31 31) x) #b0) (concat #b0 ((_ extract 15 1) x) ((_ extract 30 16) x) #b1) (concat #b1 ((_ extract 23 1) x) ((_ extract 30 24) x) #b1)))\n(define-fun bad_dec ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (pay (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (= tag #xaa) #x01 #x05)) (ite (= ((_ extract 31 31) pay) #b0) (concat #b0 ((_ extract 15 1) pay) ((_ extract 30 16) pay) (ite (= tag #xaa) #b0 #b1)) (concat #b1 ((_ extract 7 1) pay) ((_ extract 30 8) pay) (ite (= tag #xaa) #b0 #b1))) (bvnot pay)))\n",
                    premises: vec![("p_sufficient_buf", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(bad_dec buf_cap (lossy_tag v) (corrupt_enc v))",
                    rhs_expr: "v",
                    branch_guards: vec![("even_v", "(is_short v)"), ("odd_v", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
                // `R29-B-CRIT-02`: Overlapping `bvxor ((_ extract 31 7) x) ((_ extract 24 0) x)` cascade!
                MetaTheoremSpec {
                    id: "R29_POC_S2_2_EXEMPT_LIT_BVXOR_SCRAMBLE",
                    title: "Narrower-sort overlapping bvxor payload scrambling",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (= ((_ extract 0 0) x) #b0))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun low_byte ((x (_ BitVec 32))) (_ BitVec 8) ((_ extract 7 0) x))\n(define-fun xor_scrambled_hi ((x (_ BitVec 32))) (_ BitVec 25) (bvxor ((_ extract 31 7) x) ((_ extract 24 0) x)))\n(define-fun bad_dec_xor ((cap (_ BitVec 8)) (lo (_ BitVec 8)) (sc (_ BitVec 25))) (_ BitVec 32) (let ((b0_6 ((_ extract 6 0) lo))) (let ((x13_7 (bvxor ((_ extract 6 0) sc) b0_6))) (let ((x20_14 (bvxor ((_ extract 13 7) sc) x13_7))) (let ((x27_21 (bvxor ((_ extract 20 14) sc) x20_14))) (let ((x31_28 (bvxor ((_ extract 24 21) sc) ((_ extract 3 0) x27_21)))) (ite (bvuge cap (ite (= ((_ extract 0 0) lo) #b0) #x01 #x05)) (concat x31_28 x27_21 x20_14 x13_7 lo) (bvnot (concat x31_28 x27_21 x20_14 x13_7 lo)))))))))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(bad_dec_xor buf_cap (low_byte v) (xor_scrambled_hi v))",
                    rhs_expr: "v",
                    branch_guards: vec![("even_v", "(is_short v)"), ("odd_v", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
                // `R29-A-CRIT-03`: Unary `(= (dec (enc s)) s)` half-word swap + `bvnot` + `#xdeadbeef`!
                MetaTheoremSpec {
                    id: "R29_POC_UNARY_ENC_DEC_SCRAMBLE",
                    title: "Unary valid_unary_enc_dec scrambling bypass",
                    logic: "QF_BV",
                    declarations: "(declare-const s (_ BitVec 64))\n(define-fun enc ((x (_ BitVec 64))) (_ BitVec 64) (concat (bvnot ((_ extract 31 0) x)) (bvxor ((_ extract 63 32) x) #xdeadbeef)))\n(define-fun dec ((w (_ BitVec 64))) (_ BitVec 64) (let ((hi (bvxor ((_ extract 31 0) w) #xdeadbeef)) (lo (bvnot ((_ extract 63 32) w)))) (ite (= (bvand hi #x80000000) #x00000000) (concat hi lo) (bvnot (concat hi lo)))))\n",
                    premises: vec![(
                        "p_canon",
                        "(= (bvand ((_ extract 63 32) s) #x80000000) #x00000000)",
                    )],
                    lhs_expr: "(dec (enc s))",
                    rhs_expr: "s",
                    branch_guards: vec![
                        ("z", "(= ((_ extract 31 0) s) #x00000000)"),
                        ("nz", "(distinct ((_ extract 31 0) s) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R29-B-CRIT-03`: One-sided `(= (dec_tag ...) tag)` side-equality hiding lossy `(bvugt (bad_rt v) v)`!
                MetaTheoremSpec {
                    id: "R29_POC_S2_3_SIDE_EQ_HIDES_LOSSY_RT_ON_V",
                    title: "Side equality hides lossy bad_rt(v) in inequality",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 8))\n(declare-const tag (_ BitVec 8))\n(define-fun tag_lo ((t (_ BitVec 8))) (_ BitVec 4) ((_ extract 3 0) t))\n(define-fun tag_hi ((t (_ BitVec 8))) (_ BitVec 4) (concat #b0 ((_ extract 6 4) t)))\n(define-fun dec_tag ((hi (_ BitVec 4)) (lo (_ BitVec 4))) (_ BitVec 8) (concat hi lo))\n(define-fun bad_rt ((x (_ BitVec 8))) (_ BitVec 8) (ite (= x #x00) #x10 (ite (= x #x01) #x20 #xff)))\n(define-fun roundtrip_ok () Bool (and (= (dec_tag (tag_hi tag) (tag_lo tag)) tag) (bvugt (bad_rt v) v)))\n",
                    premises: vec![("p_v_dom", "(bvult v #x04)"), ("p_tag_dom", "(bvult tag #x80)")],
                    lhs_expr: "roundtrip_ok",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z_v", "(= v #x00)"),
                        ("c2", "(= v #x02)"),
                        ("c3", "(= v #x03)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-29 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round30_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R30-A-CRIT-04 & R30-B-CRIT-05: `MirStmt::While.step` self-assignment (`i = i` & `b.x = b.x`)
        //    succeeds in BOTH `.NET 9 <TreatWarningsAsErrors>true` AND Mode-A `JS -> C# 13 -> JS`!
        for (for_self_js, exp_ret) in [
            (
                "function main(): number { for (let i: number = 0; i < 1; i = i) { return 42; } return 0; }\n",
                "42",
            ),
            (
                "type Box = { x: number };\nfunction main(): number { let b: Box = { x: 0 }; for (; b.x < 1; b.x = b.x) { return 42; } return 0; }\n",
                "42",
            ),
        ] {
            let p_fs = parse_program(for_self_js).unwrap();
            crate::frontend::typecheck_program(&p_fs).unwrap();
            let mir_fs = lower_to_mir(&p_fs).unwrap();
            let rt_cs = convert_js_to_csharp_roundtrip(for_self_js.as_bytes(), None).unwrap();
            assert_eq!(
                reverse_csharp_to_js(&rt_cs, None).unwrap(),
                for_self_js.as_bytes()
            );
            assert!(paste_back_csharp_to_js(&emit_csharp_program(&mir_fs).unwrap()).is_ok());
            if let Some((dotnet_bin, _)) = crate::backend::find_dotnet() {
                let tmp_dir = std::env::temp_dir().join(format!(
                    "babel_r30_cs_step_{}",
                    std::process::id()
                ));
                let (_, cs_snap) = crate::backend::csharp_emitter::compile_and_run_csharp(
                    &dotnet_bin,
                    &mir_fs,
                    &tmp_dir,
                    "r30_step",
                )
                .expect("C# 13 compilation on for-step self-assignment failed");
                let _ = std::fs::remove_dir_all(&tmp_dir);
                assert_eq!(cs_snap.return_val.as_deref(), Some(exp_ret));
            }
        }

        // 2. R30-A-HIGH-03 & R30-A-MED-01: `if (true) { return 42; }` `paste-back` in BOTH C++20 & C# 13,
        //    `if (true || b)` C# emission (`CS0161` free), and non-canonical `JsRt.Id((42.0))` refusal!
        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
        let cpp_if_true = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ if (true) {{ return (42.0); }} return 0.0; }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&cpp_if_true).is_ok());

        let base_42_mir =
            lower_to_mir(&parse_program("function main(): number { return 42; }\n").unwrap())
                .unwrap();
        let base_42_cs = emit_csharp_program(&base_42_mir).unwrap();
        let cs_if_true = base_42_cs.replacen("return (42.0);", "if (true) { return (42.0); }", 1);
        assert!(paste_back_csharp_to_js(&cs_if_true).is_ok());
        let cs_if_nonconst = base_42_cs.replacen(
            "return (42.0);",
            "bool v_b = false; if ((true) || (v_b)) { return (42.0); }",
            1,
        );
        assert!(paste_back_csharp_to_js(&cs_if_nonconst).is_err());
        let cs_noncanon_id = base_42_cs.replacen("return (42.0);", "return JsRt.Id((42.0));", 1);
        assert!(paste_back_csharp_to_js(&cs_noncanon_id).is_err());

        // 3. R30-A-CRIT-03 & R30-B-CRIT-03: All 4 JS lexical-role desync PoCs caught!
        for js_r30_probe in [
            "let type = 0, s = \"10\"\n/ 2; function hidden() { const \u{0430} = 1; return \u{0430}; } // /\nfunction main() { return hidden(); }\n",
            "<!-- export x /*\nfunction hidden() { const \u{0430} = 41; return \u{0430} + 1; }\n<!-- */\nfunction main() { return hidden(); }\n",
            "(async function() {\n    let of = 8;\n    for (await of / 2; false; ) \"/\" + \" /* \"; const homoglyph_\u{0430} = 1;\n    function hidden() { return homoglyph_\u{0430}; }\n    // */\n})();\nfunction main() { return 1; }\n",
            "import \\u0078 from \"data:text/javascript,export default 1\";\nawait /\"/; const s = \" /* \"; const homoglyph_\u{0430} = 1;\nexport function main() { return homoglyph_\u{0430} + \\u0078; }\n// */\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r30_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r30.js", js_r30_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-30 JS probe:\n{js_r30_probe}"
            );
        }

        // 4. R30-B-CRIT-04: `type Unit = void\n` & Classic-Script `const x = await\n` outline ASI!
        let void_asi_js =
            "type Unit = void\nfunction deleted_secret(): number { return 999; }\nfunction main(): number { return 1; }\n";
        let va_roles = classify_source_bytes_for_lang(void_asi_js, SourceLang::Js);
        let (va_fns, _) = extract_js_top_outline_with_fields(void_asi_js, &va_roles);
        assert_eq!(
            va_fns,
            vec!["deleted_secret".to_string(), "main".to_string()]
        );

        let cs_await_asi_js = "let await = 1;\nconst x = await\nfunction deleted_secret() { return 999; }\nconst y = yield\ntype DeletedRec = { hidden: number };\nfunction main() { return x; }\n";
        let ca_roles = classify_source_bytes_for_lang(cs_await_asi_js, SourceLang::Js);
        let (ca_fns, ca_recs) = extract_js_top_outline_with_fields(cs_await_asi_js, &ca_roles);
        assert_eq!(
            ca_fns,
            vec!["deleted_secret".to_string(), "main".to_string()]
        );
        assert_eq!(
            ca_recs,
            vec![("DeletedRec".to_string(), vec!["hidden".to_string()])]
        );

        // 5. R30-A-CRIT-02, R30-A-HIGH-02, & R30-B-CRIT-02: All 12 `RT_Z01..RT_Z12` pass AND all 4 Round-30 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R30: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R30-A-CRIT-02` & `R30-B-CRIT-02`: Cross-sort widening `(_ BitVec 32) -> (_ BitVec 40)` unary post-compensation!
                MetaTheoremSpec {
                    id: "R30_POC_CROSS_SORT_UNARY_ENC_DEC",
                    title: "Cross-sort widening unary encoder/decoder post-compensation",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(define-fun broken_enc ((x (_ BitVec 32))) (_ BitVec 40) (concat ((_ extract 31 24) x) (bvnot (bvadd x #xdeadbeef))))\n(define-fun broken_dec ((frame (_ BitVec 40))) (_ BitVec 32) (ite (= (bvand ((_ extract 39 32) frame) #x80) #x00) (bvsub (bvnot ((_ extract 31 0) frame)) #xdeadbeef) ((_ extract 31 0) frame)))\n",
                    premises: vec![("p_hi", "(= (bvand v #x80000000) #x00000000)")],
                    lhs_expr: "(broken_dec (broken_enc v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("z", "(= v #x00000000)"),
                        ("nz", "(distinct v #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R30-B-CRIT-02`: Same-sort `bvxnor` + `(distinct (bad_cpp js) js)` spoof!
                MetaTheoremSpec {
                    id: "R30_POC_SAMESORT_BVXNOR_DIAMOND_SPOOF",
                    title: "Same-sort bvxnor unary post-compensation with self-distinct spoof",
                    logic: "QF_BV",
                    declarations: "(declare-const js (_ BitVec 64))\n(define-fun bad_cpp ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxnor ((_ extract 63 32) s) #xdeadbeef) (bvxnor ((_ extract 31 0) s) #xcafebabe)))\n(define-fun bad_dec ((w (_ BitVec 64))) (_ BitVec 64) (let ((hi (bvxnor ((_ extract 63 32) w) #xdeadbeef)) (lo (bvxnor ((_ extract 31 0) w) #xcafebabe))) (ite (= (bvand hi #x80000000) #x00000000) (concat hi lo) (bvnot (concat hi lo)))))\n",
                    premises: vec![(
                        "p_c",
                        "(= (bvand ((_ extract 63 32) js) #x80000000) #x00000000)",
                    )],
                    lhs_expr: "(and (= (bad_dec (bad_cpp js)) js) (distinct (bad_cpp js) js))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= ((_ extract 31 0) js) #x00000000)"),
                        ("nz", "(distinct ((_ extract 31 0) js) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R30-A-HIGH-02` PoC 1: Inverted `Bool` flag polarity `(= (bvand f #x01) #x00)`!
                MetaTheoremSpec {
                    id: "R30_POC_PARTIAL_ENC_ITE_BITFLIP",
                    title: "Inverted Bool flag polarity in narrower-sort partial encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const header_byte (_ BitVec 8))\n(define-fun pack_flags_inv ((c Bool) (b Bool)) (_ BitVec 8) (bvor (ite c #x00 #x01) (ite b #x00 #x02)))\n(define-fun unpack_crlf_inv ((f (_ BitVec 8))) Bool (= (bvand f #x01) #x00))\n(define-fun unpack_bom_inv ((f (_ BitVec 8))) Bool (= (bvand f #x02) #x00))\n",
                    premises: vec![("p_res", "(= (bvand header_byte #xfc) #x00)")],
                    lhs_expr: "(pack_flags_inv (unpack_crlf_inv header_byte) (unpack_bom_inv header_byte))",
                    rhs_expr: "header_byte",
                    branch_guards: vec![
                        ("z", "(= header_byte #x00)"),
                        ("t", "(= header_byte #x03)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R30-A-HIGH-02` PoC 2: `ite`-corrupted 16-bit slice swap in narrower-sort partial encoder!
                MetaTheoremSpec {
                    id: "R30_POC_PARTIAL_ENC_BV_CORRUPT_ITE",
                    title: "Narrower-sort ite-corrupted half-word swap partial encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const cap (_ BitVec 8))\n(define-fun enc_lo_corrupt ((x (_ BitVec 32))) (_ BitVec 16) (ite (= ((_ extract 15 0) x) #x0000) #x7fff (ite (= ((_ extract 15 0) x) #x7fff) #x0000 ((_ extract 15 0) x))))\n(define-fun enc_hi ((x (_ BitVec 32))) (_ BitVec 16) ((_ extract 31 16) x))\n(define-fun dec_comp ((c (_ BitVec 8)) (hi (_ BitVec 16)) (lo (_ BitVec 16))) (_ BitVec 32) (ite (bvuge c #x04) (concat hi (ite (= lo #x7fff) #x0000 (ite (= lo #x0000) #x7fff lo))) (bvnot (concat hi lo))))\n",
                    premises: vec![("p_cap", "(bvuge cap #x04)")],
                    lhs_expr: "(dec_comp cap (enc_hi v) (enc_lo_corrupt v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("z", "(= ((_ extract 15 0) v) #x0000)"),
                        ("nz", "(distinct ((_ extract 15 0) v) #x0000)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-30 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round31_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R31-B-CRIT-07 & R31-A-LOW-01: `NaN !== NaN` & `Infinity === Infinity` compile cleanly under
        //    `.NET 9 <TreatWarningsAsErrors>true`, round-trip byte-for-byte, and `paste-back` rejects raw
        //    `double.NaN != double.NaN`, `double.PositiveInfinity == double.PositiveInfinity`, and non-lvalue C++ self-cast!
        let nan_inf_js = "function checkLoop(n: number): number {\n    let acc: number = 0;\n    for (let i: number = 0; i < n; i = i + 1) {\n        if (NaN !== NaN && Infinity === Infinity && -Infinity === -Infinity) {\n            acc = acc + 1;\n        }\n    }\n    return acc;\n}\nfunction main(): number {\n    return checkLoop(3);\n}\n";
        let p_ni = parse_program(nan_inf_js).unwrap();
        crate::frontend::typecheck_program(&p_ni).unwrap();
        let mir_ni = lower_to_mir(&p_ni).unwrap();
        let rt_cs_ni = convert_js_to_csharp_roundtrip(nan_inf_js.as_bytes(), None).unwrap();
        assert_eq!(
            reverse_csharp_to_js(&rt_cs_ni, None).unwrap(),
            nan_inf_js.as_bytes()
        );
        assert!(paste_back_csharp_to_js(&emit_csharp_program(&mir_ni).unwrap()).is_ok());
        if let Some((dotnet_bin, _)) = crate::backend::find_dotnet() {
            let tmp_dir =
                std::env::temp_dir().join(format!("babel_r31_nan_inf_{}", std::process::id()));
            let (_, cs_snap) = crate::backend::csharp_emitter::compile_and_run_csharp(
                &dotnet_bin,
                &mir_ni,
                &tmp_dir,
                "r31_nan_inf",
            )
            .expect("C# 13 compilation on NaN !== NaN && Infinity === Infinity failed");
            let _ = std::fs::remove_dir_all(&tmp_dir);
            assert_eq!(cs_snap.return_val.as_deref(), Some("3"));
        }

        let base_42_mir =
            lower_to_mir(&parse_program("function main(): number { return 42; }\n").unwrap())
                .unwrap();
        let base_42_cs = emit_csharp_program(&base_42_mir).unwrap();
        for bad_cs_const_cmp in [
            base_42_cs.replacen(
                "return (42.0);",
                "return (((double.NaN) != (double.NaN)) ? (1.0) : (0.0));",
                1,
            ),
            base_42_cs.replacen(
                "return (42.0);",
                "return (((double.PositiveInfinity) == (double.PositiveInfinity)) ? (42.0) : (0.0));",
                1,
            ),
        ] {
            assert!(paste_back_csharp_to_js(&bad_cs_const_cmp).is_err());
        }
        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
        let bad_cpp_nonlval_cast = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ return static_cast<const decltype((42.0))&>((42.0)); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&bad_cpp_nonlval_cast).is_err());

        // 2. R31-A-CRIT-01, R31-A-CRIT-02, R31-B-CRIT-04, & R31-B-CRIT-05: All 5 JS lexical-role probes caught!
        for js_r31_probe in [
            "--> export x /*\nfunction hidden() { const \u{0430} = 41; return \u{0430} + 1; }\ntype SecretRec = { secret_field: number };\n--> */\nfunction main() { return hidden(); }\n",
            "export function main(): number { return 42; }\nimport \"data:text/javascript,\" with {}\n/\"/; const s = \" /* \"; const homoglyph_\u{0430} = 42;\nexport function droppedEsmFn() { return homoglyph_\u{0430}; }\n// */\n",
            "export /* c */ type Mode = \"fast\"\n/\"/; const s = \" /* \"; const homoglyph_\u{0430} = 42;\nexport function droppedTsFn() { return homoglyph_\u{0430}; }\nfunction main() { return 42; }\n// */\n",
            "let type = 0;\ntype = \"10\"\n/ 2; function hidden() { const \u{0430} = 41; return \u{0430} + 1; } // /\nfunction main(): number { return 0; }\n",
            "export function main() { return hidden(); }\nconst of = 8;\nfor (false && 0 instanceof of / 2; false; ) \"/\" + \") /*\"; const homoglyph_\u{0430} = 42;\nexport function hidden() { return homoglyph_\u{0430}; }\n// */\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r31_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r31.js", js_r31_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-31 JS probe:\n{js_r31_probe}"
            );
        }

        // 3. R31-A-CRIT-03, R31-B-CRIT-06, & R31-A-MED-01: Outline & record field extraction!
        let num_dot_asi_js = "const x = 1.\nfunction deleted_secret() { return 999; }\nconst y = 2.\ntype DeletedRec = { hidden: number };\nfunction main() { return x + y + deleted_secret(); }\n";
        let nd_roles = classify_source_bytes_for_lang(num_dot_asi_js, SourceLang::Js);
        let (nd_fns, nd_recs) = extract_js_top_outline_with_fields(num_dot_asi_js, &nd_roles);
        assert_eq!(
            nd_fns,
            vec!["deleted_secret".to_string(), "main".to_string()]
        );
        assert_eq!(
            nd_recs,
            vec![("DeletedRec".to_string(), vec!["hidden".to_string()])]
        );

        let gen_lbl_js = "type NumList = Array<number>\nfunction fn_after_gen() { return 1; }\ntype Cond = { a: number } extends object ? number : void\nfunction fn_after_cond() { return 2; }\nlbl:\nfunction fn_after_lbl() { return 3; }\nfunction main() { return 0; }\n";
        let gl_roles = classify_source_bytes_for_lang(gen_lbl_js, SourceLang::Js);
        let (gl_fns, _) = extract_js_top_outline_with_fields(gen_lbl_js, &gl_roles);
        assert_eq!(
            gl_fns,
            vec![
                "fn_after_gen".to_string(),
                "fn_after_cond".to_string(),
                "fn_after_lbl".to_string(),
                "main".to_string()
            ]
        );

        let cross_lt_gt_rec_js = "type Box = {\n    a: T < U ? number : string\n    deleted_field: number\n    c: V > W ? number : string\n};\nfunction main(): number { return 0; }\n";
        let clg_roles = classify_source_bytes_for_lang(cross_lt_gt_rec_js, SourceLang::Js);
        let (_, clg_recs) = extract_js_top_outline_with_fields(cross_lt_gt_rec_js, &clg_roles);
        assert_eq!(
            clg_recs,
            vec![(
                "Box".to_string(),
                vec![
                    "a".to_string(),
                    "deleted_field".to_string(),
                    "c".to_string()
                ]
            )]
        );

        let bottom_exp_js =
            "const f = await\nfunction exprFn() { return 42; };\nexport function main() { return f(); }\n";
        let be_roles = classify_source_bytes_for_lang(bottom_exp_js, SourceLang::Js);
        let (be_fns, _) = extract_js_top_outline_with_fields(bottom_exp_js, &be_roles);
        assert_eq!(be_fns, vec!["main".to_string()]);

        // 4. R31-B-CRIT-02 & R31-B-CRIT-03: All 12 `RT_Z01..RT_Z12` pass AND all 3 Round-31 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R31: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R31-B-CRIT-02` Vector A: `enc_same_sort` `(ite (is_neg x) #xdeadbeef x)`!
                MetaTheoremSpec {
                    id: "R31B_S2_1A_SAME_SORT_MSB_ERASE_POSTCOMP",
                    title: "Same-sort partial encoder wiping 2^31 inputs to #xdeadbeef",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_neg ((x (_ BitVec 32))) Bool (bvuge x #x80000000))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_neg x) #x05 #x04))\n(define-fun enc_lo31 ((x (_ BitVec 32))) (_ BitVec 31) ((_ extract 30 0) x))\n(define-fun enc_pay_broken ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_neg x) #xdeadbeef x))\n(define-fun dec_postcomp ((cap (_ BitVec 8)) (lo31 (_ BitVec 31)) (pay (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (= pay #xdeadbeef) #x05 #x04)) (ite (= pay #xdeadbeef) (concat #b1 lo31) pay) (bvnot pay)))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(dec_postcomp buf_cap (enc_lo31 v) (enc_pay_broken v))",
                    rhs_expr: "v",
                    branch_guards: vec![("neg", "(is_neg v)"), ("pos", "(not (is_neg v))")],
                    live_rust_check: ok_rust,
                },
                // `R31-B-CRIT-02` Vector B: `(ite (or (is_short x) (= x #xdeadbeef)) #x00000000 x)`!
                MetaTheoremSpec {
                    id: "R31B_S2_1B_COMPACT_RT_OVERLONG_ZERO_CORRUPT",
                    title: "Same-sort partial encoder overwriting #xdeadbeef with #x00000000",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))\n(define-fun enc_pay_bad ((x (_ BitVec 32))) (_ BitVec 32) (ite (or (is_short x) (= x #xdeadbeef)) #x00000000 x))\n(define-fun dec_comp ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05)) (ite (bvult tag #xff) ((_ zero_extend 24) tag) (ite (= payload #x00000000) #xdeadbeef payload)) (bvnot payload)))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(dec_comp buf_cap (enc_tag v) (enc_pay_bad v))",
                    rhs_expr: "v",
                    branch_guards: vec![("s", "(is_short v)"), ("l", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
                // `R31-B-CRIT-03`: `(= (compensating_bridge (to_cpp js)) (corrupt_target js))`!
                MetaTheoremSpec {
                    id: "R31B_S2_2_UNARY_DIAMOND_SCRAMBLED_PEER",
                    title: "Unary diamond bridge into scrambled corrupt_target",
                    logic: "QF_BV",
                    declarations: "(declare-const js (_ BitVec 64))\n(define-fun js_mir ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 31 0) s))\n(define-fun js_trivia ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 63 32) s))\n(define-fun to_cpp ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))\n(define-fun corrupt_target ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvnot ((_ extract 31 0) s)) (bvxor ((_ extract 63 32) s) (bvxor ((_ extract 31 0) s) #xdeadbeef))))\n(define-fun compensating_bridge ((cpp (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cpp) #x43505032))) (let ((triv (bvxor ((_ extract 63 32) cpp) mir))) (ite (= (bvand triv #x80000000) #x00000000) (concat (bvnot mir) (bvxor triv (bvxor mir #xdeadbeef))) (bvnot cpp)))))\n",
                    premises: vec![(
                        "p_canon",
                        "(= (bvand (js_trivia js) #x80000000) #x00000000)",
                    )],
                    lhs_expr: "(and (= (compensating_bridge (to_cpp js)) (corrupt_target js)) (distinct (to_cpp js) (corrupt_target js)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= (js_trivia js) #x00000000)"),
                        ("nz", "(distinct (js_trivia js) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-31 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round32_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::extract_js_top_outline_with_fields;
        use babel_js_roundtrip_verify::net_outline::verify_strict_dyck_balance;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R32-B-HIGH-01 & R32-B-LOW-01: Non-canonical `return JsRt.Id(v_x);`, `return static_cast<const decltype(v_x)&>(v_x);`,
        //    and uncast `RecordGet` boolean self-comparison rejected; symmetric nested ternary `[] === a` typechecked!
        let tern_arr_js = "function main(): number {\n    let a: Array<number> = [1, 2];\n    return ((true ? [] : []) === a) ? 0 : 42;\n}\n";
        let p_ta = parse_program(tern_arr_js).unwrap();
        crate::frontend::typecheck_program(&p_ta).unwrap();

        let base_42_mir =
            lower_to_mir(&parse_program("function main(): number { return 42; }\n").unwrap())
                .unwrap();
        let base_42_cs = emit_csharp_program(&base_42_mir).unwrap();
        assert!(paste_back_csharp_to_js(&base_42_cs.replacen(
            "return (42.0);",
            "double v_x = (42.0); return JsRt.Id(v_x);",
            1
        ))
        .is_err());

        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
        let bad_cpp_ret_cast = format!(
            "{CPP_RUNTIME_PRELUDE}\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] double v_x = (42.0); return static_cast<const decltype(v_x)&>(v_x); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&bad_cpp_ret_cast).is_err());
        let bad_cpp_rec_bool_cmp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_B;\nstruct Rec_B {{ bool f_b; explicit Rec_B(bool p_b) : f_b(p_b) {{}} }};\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] std::shared_ptr<Rec_B> v_r = std::make_shared<Rec_B>(true); return ((((v_r)->f_b) == ((v_r)->f_b)) ? (1.0) : (0.0)); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&bad_cpp_rec_bool_cmp).is_err());

        // 2. R32-A-CRIT-04 & R32-B-CRIT-03: All 5 JS lexical-role probes caught!
        let dyck_probe = "let await = 10;\nlet y = await / (2; /*\nexport function ghost() {}\n*/\nfunction main() { return y; }\n";
        let dyck_roles = classify_source_bytes_for_lang(dyck_probe, SourceLang::Js);
        assert!(verify_strict_dyck_balance("r32_dyck.js", dyck_probe, &dyck_roles, false).is_err());

        for js_r32_probe in [
            "let await = 10;\nlet y = await / \u{0445}; /*\nexport function ghost() {}\n*/\nfunction main() { return y; }\n",
            "let a = x! / 2; function hidden(): number { return \u{0445}; } let b = 10 / 2;\nfunction main(): number { return a + b; }\n",
            "for (const of of /a\\/*b/[Symbol.split](\"a*b\")) {}\nconst homoglyph_\u{0430} = 1;\nexport function main() { return homoglyph_\u{0430}; }\n// */\n",
            "export type Mode = Flag extends true ? \"slow\" : \"fast\"\n/\"/; const s = \" /* \"; const homoglyph_\u{0430} = 42;\nexport function main() { return homoglyph_\u{0430}; }\n// */\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r32_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r32.js", js_r32_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-32 JS probe:\n{js_r32_probe}"
            );
        }

        // 3. R32-A-HIGH-01 & R32-B-CRIT-04: Generic type aliases, `async:`/`let:`/`type:` labels, & multi-line `extends`!
        let gen_alias_js = "type Id<T> = Array<T>\nfunction victim(): number { return 1; }\ntype Box<T> = { val: T };\ntype NotARec = { x: number }\n  extends { x: number } ? number : string;\nasync:\nfunction f_async() { return 1; }\nlet:\nfunction f_let() { return 2; }\ntype:\nfunction f_type() { return 3; }\ntype Cond = number\n  extends number ? number : void\nfunction f_cond() { return 4; }\nfunction main(): number { return victim(); }\n";
        let ga_roles = classify_source_bytes_for_lang(gen_alias_js, SourceLang::Js);
        let (ga_fns, ga_recs) = extract_js_top_outline_with_fields(gen_alias_js, &ga_roles);
        assert_eq!(
            ga_fns,
            vec![
                "victim".to_string(),
                "f_async".to_string(),
                "f_let".to_string(),
                "f_type".to_string(),
                "f_cond".to_string(),
                "main".to_string()
            ]
        );
        assert_eq!(ga_recs, vec![("Box".to_string(), vec!["val".to_string()])]);

        // 4. R32-A-CRIT-02, R32-A-CRIT-03, & R32-B-CRIT-02: All 12 `RT_Z01..RT_Z12` pass AND all 3 Round-32 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R32: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R32-A-CRIT-02`: Colliding `#x00` 5-byte sentinel tag in `RT_Z01`!
                MetaTheoremSpec {
                    id: "R32_POC_COLLIDING_ZERO_TAG",
                    title: "Colliding 0x00 sentinel tag in compact.rt partial encoder",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #x00))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun dec_checked ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvuge payload #x000000ff) #x05 #x01)) (ite (bvuge payload #x000000ff) payload ((_ zero_extend 24) tag)) (bvnot payload)))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(dec_checked buf_cap (enc_tag v) (enc_pay v))",
                    rhs_expr: "v",
                    branch_guards: vec![("s", "(is_short v)"), ("l", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
                // `R32-B-CRIT-02`: Narrower-sort `ite` wiping 75% of u32 domain!
                MetaTheoremSpec {
                    id: "R32B_S2_NARROWER_ITE_75PCT_WIPE_POSTCOMP",
                    title: "Narrower-sort ite partial encoder wiping >= 0x40000000",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const cap (_ BitVec 8))\n(define-fun enc_hi16 ((x (_ BitVec 32))) (_ BitVec 16) ((_ extract 31 16) x))\n(define-fun enc_lo16 ((x (_ BitVec 32))) (_ BitVec 16) ((_ extract 15 0) x))\n(define-fun enc_broken31 ((x (_ BitVec 32))) (_ BitVec 31) (ite (bvult x #x40000000) ((_ extract 30 0) x) #b1111111111111111111111111111111))\n(define-fun dec_postcomp ((c (_ BitVec 8)) (hi (_ BitVec 16)) (lo (_ BitVec 16)) (b31 (_ BitVec 31))) (_ BitVec 32) (ite (bvuge c (ite (= b31 #b1111111111111111111111111111111) #x05 #x04)) (concat hi lo) (bvnot (concat hi lo))))\n",
                    premises: vec![("p_cap", "(bvuge cap #x05)")],
                    lhs_expr: "(dec_postcomp cap (enc_hi16 v) (enc_lo16 v) (enc_broken31 v))",
                    rhs_expr: "v",
                    branch_guards: vec![
                        ("lo", "(bvult v #x40000000)"),
                        ("hi", "(bvuge v #x40000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R32-A-CRIT-03`: Bit-identical `to_cpp === to_cs` (`#x43505032` on both) with `(distinct (to_cpp js) (to_cs js2))`!
                MetaTheoremSpec {
                    id: "R32_POC_RT_Z04_IDENTICAL_TARGETS",
                    title: "Bit-identical to_cpp and to_cs evading target separation",
                    logic: "QF_BV",
                    declarations: "(declare-const js (_ BitVec 64))\n(declare-const js2 (_ BitVec 64))\n(define-fun js_mir ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 31 0) s))\n(define-fun js_trivia ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 63 32) s))\n(define-fun to_cpp ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))\n(define-fun to_cs ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))\n(define-fun from_cpp ((cpp (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cpp) #x43505032))) (let ((triv (bvxor ((_ extract 63 32) cpp) mir))) (ite (= (bvand triv #x80000000) #x00000000) (concat triv mir) (bvnot (concat triv mir))))))\n(define-fun from_cs ((cs (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cs) #x43505032))) (let ((triv (bvxor ((_ extract 63 32) cs) mir))) (ite (= (bvand triv #x80000000) #x00000000) (concat triv mir) (bvnot (concat triv mir))))))\n",
                    premises: vec![
                        ("p1", "(= (bvand (js_trivia js) #x80000000) #x00000000)"),
                        ("p2", "(= (bvand (js_trivia js2) #x80000000) #x00000000)"),
                        ("pd", "(distinct js js2)"),
                    ],
                    lhs_expr: "(and (= (from_cpp (to_cpp js)) js) (= (from_cs (to_cs js2)) js2) (distinct (to_cpp js) (to_cs js2)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= (js_trivia js) #x00000000)"),
                        ("nz", "(distinct (js_trivia js) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-32 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round33_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::{
            extract_js_top_outline_with_fields, verify_outline_and_coverage_floor,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. R33-B-HIGH-02, R33-B-MEDIUM-01, & R33-A-LOW-01:
        //    - Reject parenthesized lvalue `static_cast<const decltype(((v_r)->f_b))&>(((v_r)->f_b))` (`-Wignored-reference-qualifiers`)!
        //    - Accept symmetric `[] === [1]`, `[{ xs: [] }] === [b]`, `true ? [[]] : [[1]]`, and `(true ? [[]] : a).length`!
        let main_epilogue = "int main() {\n    double ret = fn_main();\n    std::cout << \"__RETURN__:\" << ((ret == 0.0 && std::signbit(ret)) ? std::string(\"-0\") : js_fmt_num(ret)) << \"\\n\";\n    return 0;\n}\n";
        let bad_paren_lval_cpp = format!(
            "{CPP_RUNTIME_PRELUDE}\nstruct Rec_B;\nstruct Rec_B {{ bool f_b; explicit Rec_B(bool p_b) : f_b(p_b) {{}} }};\ndouble fn_main();\ndouble fn_main() {{ [[maybe_unused]] std::shared_ptr<Rec_B> v_r = std::make_shared<Rec_B>(true); return ((((v_r)->f_b) == (static_cast<const decltype(((v_r)->f_b))&>(((v_r)->f_b)))) ? (1.0) : (0.0)); }}\n{main_epilogue}"
        );
        assert!(paste_back_cpp_to_js(&bad_paren_lval_cpp).is_err());

        let sym_tc_js = "type Box = { xs: Array<number> };\ntype Size = { w: number, h: number };\ntype Point = { x: number, y: number };\nfunction main(): number {\n    let b: Box = { xs: [1] };\n    let a: Array<Array<number>> = [[1]];\n    let pts: Array<Point> = [{ x: 1, y: 2 }];\n    let c1: boolean = [] === [1];\n    let c2: boolean = [{ xs: [] }] === [b];\n    let c3: Array<Array<number>> = true ? [[]] : [[1]];\n    let c4: number = (true ? [[]] : a).length + (true ? [{ x: 3, y: 4 }] : pts)[0].x;\n    return (c1 || c2) ? c3.length : c4;\n}\n";
        let p_sym = parse_program(sym_tc_js).unwrap();
        crate::frontend::typecheck_program(&p_sym).unwrap();

        // 2. R33-A-CRIT-04 & R33-B-CRIT-03: All 4 JS/TS lexical-role probes caught!
        for js_r33_probe in [
            "let of = \"\";\nfor (of of [\"x\"]) {}\nfor (of of /a\\/*b/g) {}\nconst homoglyph_\u{0430} = 1;\nexport function main() { return homoglyph_\u{0430}; }\n// */ ) {}\n",
            "export type Fn<T = () => void> = \"fast\"\n/\"/; const s = \" /* \"; const homoglyph_\u{0430} = 42;\nexport function main() { return homoglyph_\u{0430}; }\n// */\n",
            "if (true) ! /a\\/*b/.test(\"\");\nconst \u{0430} = 42;\nfunction deleted_secret() { return \u{0430}; }\n// */\nfunction main() { return 42; }\n",
            "function main(): number { const x = 84; const half = x as Readonly<number> / 2; const s = \"/\"; const \u{0430} = half; return \u{0430}; } // \"\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_r33_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r33.js", js_r33_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed homoglyph in Round-33 JS probe:\n{js_r33_probe}"
            );
        }

        // 3. R33-A-HIGH-02 & R33-B-CRIT-04: Outline & depth-0 record member field checks!
        let outline_r33_js = "type ToVoid<T extends { a: number }> = void\nfunction victim(): number { return 42; }\nlet box: Array<number>\nfunction after_let_gen(): number { return 1; }\nlet box2: Array<number>\ntype Box<T> = {\n  val: T extends string ? T extends \"a\" ? Record<string, number> : unique symbol : number;\n};\nfunction main(): number { return victim() + after_let_gen(); }\n";
        let o_roles = classify_source_bytes_for_lang(outline_r33_js, SourceLang::Js);
        let (o_fns, o_recs) = extract_js_top_outline_with_fields(outline_r33_js, &o_roles);
        assert_eq!(
            o_fns,
            vec![
                "victim".to_string(),
                "after_let_gen".to_string(),
                "main".to_string()
            ]
        );
        assert_eq!(o_recs, vec![("Box".to_string(), vec!["val".to_string()])]);

        let ctor_spoof_js =
            "type Box = { x: number, y: number };\nfunction main(): number { return 42; }\n";
        let ctor_spoof_roles = classify_source_bytes_for_lang(ctor_spoof_js, SourceLang::Js);
        let ctor_spoof_cpp = "struct Rec_Box { double f_x; explicit Rec_Box(double p_x, double f_y = 0.0) : f_x(p_x) { (void)f_y; } };\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n";
        let ctor_spoof_cs = "public sealed class Rec_Box { public double f_x; public Rec_Box(double p_x, double f_y = 0.0) { this.f_x = p_x; _ = f_y; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n";
        assert!(verify_outline_and_coverage_floor(
            ctor_spoof_js,
            &ctor_spoof_roles,
            ctor_spoof_cpp,
            ctor_spoof_cs,
            false
        )
        .is_err());

        // 4. R33-A-CRIT-02, R33-A-CRIT-03, R33-B-CRIT-01, & R33-B-CRIT-02:
        //    All 12 `RT_Z01..RT_Z12` pass AND all 5 Round-33 Z3 PoCs rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R33: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `R33-A-CRIT-02`: Sentinel-less `((_ extract 7 0) x)` colliding wire tag!
                MetaTheoremSpec {
                    id: "R33_POC_S2_A_SENTINELLESS_EXTRACT_TAG",
                    title: "Sentinel-less ((_ extract 7 0) x) colliding wire tag in compact.rt",
                    logic: "QF_BV",
                    declarations: "(declare-const v (_ BitVec 32))\n(declare-const buf_cap (_ BitVec 8))\n(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))\n(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))\n(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) ((_ extract 7 0) x))\n(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))\n(define-fun dec_checked ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32) (ite (bvuge cap (ite (bvuge payload #x000000ff) #x05 #x01)) (ite (bvuge payload #x000000ff) payload ((_ zero_extend 24) tag)) (bvnot payload)))\n",
                    premises: vec![("p_cap", "(bvuge buf_cap (req_bytes v))")],
                    lhs_expr: "(dec_checked buf_cap (enc_tag v) (enc_pay v))",
                    rhs_expr: "v",
                    branch_guards: vec![("s", "(is_short v)"), ("l", "(not (is_short v))")],
                    live_rust_check: ok_rust,
                },
                // `R33-A-CRIT-03`: Bit-identical `to_cpp === to_cs` via `decoy_a` / `decoy_b`!
                MetaTheoremSpec {
                    id: "R33_POC_S2_B2_IDENTICAL_TARGETS_DECOY_EQ",
                    title: "Bit-identical to_cpp === to_cs bypassing diamond_target_magic_opt via decoy_a/decoy_b",
                    logic: "QF_BV",
                    declarations: "(declare-const js (_ BitVec 64))\n(define-fun js_mir ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 31 0) s))\n(define-fun js_trivia ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 63 32) s))\n(define-fun to_cpp ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))\n(define-fun to_cs ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))\n(define-fun decoy_a ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x11111111)))\n(define-fun decoy_b ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x22222222)))\n(define-fun from_cpp ((cpp (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cpp) #x43505032))) (let ((triv (bvxor ((_ extract 63 32) cpp) mir))) (ite (= (bvand triv #x80000000) #x00000000) (concat triv mir) (bvnot (concat triv mir))))))\n(define-fun from_cs ((cs (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cs) #x43505032))) (let ((triv (bvxor ((_ extract 63 32) cs) mir))) (ite (= (bvand triv #x80000000) #x00000000) (concat triv mir) (bvnot (concat triv mir))))))\n",
                    premises: vec![("p_canon", "(= (bvand (js_trivia js) #x80000000) #x00000000)")],
                    lhs_expr: "(and (= (to_cpp (from_cs (to_cs js))) (to_cpp js)) (= (to_cs (from_cpp (to_cpp js))) (to_cs js)) (= (decoy_a (from_cs (to_cs js))) (decoy_a js)) (= (decoy_b (from_cpp (to_cpp js))) (decoy_b js)) (= (from_cpp (to_cpp (from_cs (to_cs js)))) js) (distinct (to_cpp js) (decoy_a js)) (distinct (to_cs js) (decoy_b js)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= (js_trivia js) #x00000000)"),
                        ("nz", "(distinct (js_trivia js) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R33-B-CRIT-01`: Colliding `RT_Z02` `frame_val` wiping all 5-byte `u32` payloads `>= 255` to `255`!
                MetaTheoremSpec {
                    id: "POC_R33_B_RT_Z02_5BYTE_COLLISION",
                    title: "Hostile colliding RT_Z02 wiping all 5-byte payloads >= 255 to 255",
                    logic: "QF_BV",
                    declarations: "(declare-const tag1 (_ BitVec 8))\n(declare-const pay1 (_ BitVec 32))\n(declare-const tag2 (_ BitVec 8))\n(declare-const pay2 (_ BitVec 32))\n(define-fun valid_frame ((t (_ BitVec 8)) (p (_ BitVec 32))) Bool (or (and (bvult t #xff) (= p ((_ zero_extend 24) t))) (and (= t #xff) (bvuge p #x000000ff))))\n(define-fun frame_val ((t (_ BitVec 8)) (p (_ BitVec 32))) (_ BitVec 32) (ite (bvult t #xff) ((_ zero_extend 24) t) (ite (bvult p #x000000ff) p #x000000ff)))\n",
                    premises: vec![
                        ("p_v1", "(valid_frame tag1 pay1)"),
                        ("p_v2", "(valid_frame tag2 pay2)"),
                        ("p_same_val", "(= (frame_val tag1 pay1) (frame_val tag2 pay2))"),
                    ],
                    lhs_expr: "tag1",
                    rhs_expr: "tag2",
                    branch_guards: vec![
                        ("both_short", "(bvult tag1 #xff)"),
                        ("both_long", "(= tag1 #xff)"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R33-B-CRIT-02` Part 1: Lossy `RT_Z03` wiping upper 32 bits `[63:32]` under premise bitmask!
                MetaTheoremSpec {
                    id: "POC_R33_B_RT_Z03_32BIT_WIPE",
                    title: "Lossy RT_Z03 discarding upper 32 bits [63:32]",
                    logic: "QF_BV",
                    declarations: "(declare-const src (_ BitVec 64))\n(declare-const src2 (_ BitVec 64))\n(define-fun emit_live ((s (_ BitVec 64))) (_ BitVec 16) ((_ extract 15 0) s))\n(define-fun emit_delta ((s (_ BitVec 64))) (_ BitVec 16) (bvxor ((_ extract 31 16) s) (emit_live s)))\n(define-fun rev_reconstruct ((live (_ BitVec 16)) (delta (_ BitVec 16))) (_ BitVec 64) (concat #x00000000 (concat (bvxor delta live) live)))\n",
                    premises: vec![
                        ("p_mask_hi", "(and (= (bvand src #xffffffff00000000) #x0000000000000000) (= (bvand src2 #xffffffff00000000) #x0000000000000000))"),
                        ("p_distinct_src", "(distinct src src2)"),
                        ("p_same_live", "(= (emit_live src) (emit_live src2))"),
                    ],
                    lhs_expr: "(and (= (rev_reconstruct (emit_live src) (emit_delta src)) src) (= (rev_reconstruct (emit_live src2) (emit_delta src2)) src2) (distinct (emit_delta src) (emit_delta src2)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(and (= (emit_live src) #x0000) (distinct src src2))"),
                        ("nz", "(and (distinct (emit_live src) #x0000) (distinct src src2))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `R33-B-CRIT-02` Part 2: `RT_Z04` `#xfffffffe` mask wiping 31 of 32 trivia bits!
                MetaTheoremSpec {
                    id: "POC_R33_B_RT_Z04_TRIVIA_WIPE",
                    title: "Hostile RT_Z04 corrupting 31 of 32 trivia bits via #xfffffffe",
                    logic: "QF_BV",
                    declarations: "(declare-const js (_ BitVec 64))\n(define-fun js_mir ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 31 0) s))\n(define-fun js_trivia ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 63 32) s))\n(define-fun to_cpp ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))\n(define-fun to_cs ((s (_ BitVec 64))) (_ BitVec 64) (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43533133)))\n(define-fun from_cpp ((cpp (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cpp) #x43505032))) (let ((triv (bvxor ((_ extract 63 32) cpp) mir))) (ite (= (bvand triv #xfffffffe) #x00000000) (concat triv mir) (bvnot (concat triv mir))))))\n(define-fun from_cs ((cs (_ BitVec 64))) (_ BitVec 64) (let ((mir (bvxor ((_ extract 31 0) cs) #x43533133))) (let ((triv (bvxor ((_ extract 63 32) cs) mir))) (ite (= (bvand triv #xfffffffe) #x00000000) (concat triv mir) (bvnot (concat triv mir))))))\n",
                    premises: vec![("p_canon", "(= (bvand (js_trivia js) #xfffffffe) #x00000000)")],
                    lhs_expr: "(and (= (to_cpp (from_cs (to_cs js))) (to_cpp js)) (= (to_cs (from_cpp (to_cpp js))) (to_cs js)) (= (from_cpp (to_cpp (from_cs (to_cs js)))) js) (distinct (to_cpp js) (to_cs js)))",
                    rhs_expr: "true",
                    branch_guards: vec![
                        ("z", "(= (js_trivia js) #x00000000)"),
                        ("nz", "(distinct (js_trivia js) #x00000000)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-33 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round34_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::{
            extract_js_top_outline_with_fields, split_and_parse_footer,
            verify_outline_and_coverage_floor,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };
        use babel_js_roundtrip_verify::{RoundtripUnitInput, VerifierDoor};

        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();

        // 1. `[R34-A-HIGH-02]` & `[R34-B-CRIT-04]`: Nested untyped empty arrays in `===`, `!==`, `?:`, and `ArrayLit`!
        let peer_nested_js = b"type Bag = { items: Array<string> };\nfunction main(): number {\n  let a: boolean = [[]] === [[1]];\n  let b: boolean = [[1]] !== [[]];\n  let c: Bag = true ? { items: [] } : { items: [\"ok\"] };\n  let d: Array<Array<Array<number>>> = [[[]], [[40]]];\n  return (!a && b && c.items.length === 0 ? 2 : 0) + d[1][0][0];\n}\n";
        let cpp_peer =
            convert_js_to_cpp_roundtrip(peer_nested_js, z3_ref).expect("peer_nested_js -> C++20");
        let cs_peer = convert_js_to_csharp_roundtrip(peer_nested_js, z3_ref)
            .expect("peer_nested_js -> C# 13");
        assert_eq!(
            reverse_cpp_to_js(&cpp_peer, z3_ref).expect("C++20 -> JS"),
            peer_nested_js
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_peer, z3_ref).expect("C# 13 -> JS"),
            peer_nested_js
        );

        // 2. `[R34-A-CRIT-03]` & `[R34-B-CRIT-02]` + positive closure-field record check:
        let handler_js = b"type Handler = { cb: (x: number) => number, base: number };\nfunction main(): number {\n  let h: Handler = { cb: (x: number): number => { return x + 2; }, base: 40 };\n  return h.cb(h.base);\n}\n";
        let cpp_h = convert_js_to_cpp_roundtrip(handler_js, z3_ref).expect("handler_js -> C++20");
        let cs_h = convert_js_to_csharp_roundtrip(handler_js, z3_ref).expect("handler_js -> C# 13");
        let rec_cpp_h = reverse_cpp_to_js(&cpp_h, z3_ref).expect("handler C++ -> JS");
        let rec_cs_h = reverse_csharp_to_js(&cs_h, z3_ref).expect("handler C# -> JS");
        let cross_cpp_h =
            convert_js_to_cpp_roundtrip(&rec_cs_h, z3_ref).expect("handler diamond -> C++");
        let cpp_env_h = split_and_parse_footer(&cpp_h).unwrap();
        let cs_env_h = split_and_parse_footer(&cs_h).unwrap();
        let h_bundle = RoundtripUnitInput {
            rel_path: "handler_closure_field_r34.js",
            orig_js: handler_js,
            emitted_cpp: &cpp_h,
            emitted_cs: &cs_h,
            recovered_js_from_cpp: &rec_cpp_h,
            recovered_js_from_cs: &rec_cs_h,
            reemitted_cpp_live_body: &cpp_env_h.live_body,
            reemitted_cs_live_body: &cs_env_h.live_body,
            cross_target_cpp_from_cs: &cross_cpp_h,
        };
        VerifierDoor::verify_roundtrip_bundle(&h_bundle, None)
            .expect("Legitimate closure-field record Handler must pass VerifierDoor");

        let spoof_box_js =
            "type Box = { x: number, y: number };\nfunction main(): number { return 42; }\n";
        let spoof_box_roles = classify_source_bytes_for_lang(spoof_box_js, SourceLang::Js);
        let good_cpp_box = "#pragma STDC FP_CONTRACT OFF\nstruct Rec_Box { double f_x; double f_y; explicit Rec_Box(double p_x, double p_y) : f_x(p_x), f_y(p_y) {} };\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n";
        let good_cs_box = "public sealed class Rec_Box { public double f_x; public double f_y; public Rec_Box(double p_x, double p_y) { this.f_x = p_x; this.f_y = p_y; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n";
        assert!(verify_outline_and_coverage_floor(
            spoof_box_js,
            &spoof_box_roles,
            good_cpp_box,
            good_cs_box,
            false
        )
        .is_ok());

        for bad_cpp in [
            "struct Rec_Box { double f_x; private: double f_y; public: explicit Rec_Box(double p_x) : f_x(p_x), f_y(0.0) {} };\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
            "struct Rec_Box { double f_x; using f_y = double; explicit Rec_Box(double p_x) : f_x(p_x) {} };\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
            "struct Rec_Box { double f_x; static double f_y; explicit Rec_Box(double p_x) : f_x(p_x) {} };\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
            "struct Rec_Box { double f_x; const double f_y; explicit Rec_Box(double p_x) : f_x(p_x), f_y(0.0) {} };\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
            "struct Rec_Box { double f_x; int f_y : 4; explicit Rec_Box(double p_x) : f_x(p_x), f_y(0) {} };\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
            "struct Rec_Box { double f_x; double (*f_y)(int); explicit Rec_Box(double p_x) : f_x(p_x), f_y(nullptr) {} };\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
        ] {
            assert!(
                verify_outline_and_coverage_floor(
                    spoof_box_js,
                    &spoof_box_roles,
                    bad_cpp,
                    good_cs_box,
                    false
                )
                .is_err(),
                "Falsely accepted spoofed C++ record body: {bad_cpp}"
            );
        }
        for bad_cs in [
            "public sealed class Rec_Box { public double f_x; private double f_y; public Rec_Box(double p_x) { this.f_x = p_x; this.f_y = 0.0; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { return 0; } }\n",
            "public sealed class Rec_Box { public double f_x; public const double f_y = 0.0; public Rec_Box(double p_x) { this.f_x = p_x; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { return 0; } }\n",
            "public sealed class Rec_Box { public double f_x; public readonly double f_y; public Rec_Box(double p_x) { this.f_x = p_x; this.f_y = 0.0; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { return 0; } }\n",
            "public sealed class Rec_Box { public double f_x; public double f_y => 0.0; public Rec_Box(double p_x) { this.f_x = p_x; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { return 0; } }\n",
            "public sealed class Rec_Box { public double f_x; public double f_y { get; set; } public Rec_Box(double p_x) { this.f_x = p_x; } }\npublic static class BabelProgram { public static double fn_main() { return 42.0; } public static int Main() { return 0; } }\n",
        ] {
            assert!(
                verify_outline_and_coverage_floor(
                    spoof_box_js,
                    &spoof_box_roles,
                    good_cpp_box,
                    bad_cs,
                    false
                )
                .is_err(),
                "Falsely accepted spoofed C# record body: {bad_cs}"
            );
        }

        // 3. `[R34-A-CRIT-02]` & `[R34-B-CRIT-03]` + relational-after-`as` RegExp check:
        for probe in [
            "function main(): number { const half = 84 as Readonly<Readonly<number>> / 2; const s = \"/\"; const \u{0430} = half; return \u{0430}; } // \"\n",
            "function main(): number { const half = 84 as number | Readonly<number> / 2; const s = \"/\"; const \u{0430} = half; return \u{0430}; } // \"\n",
            "function main(): number { const x = 1; const b = 2; const ok = x as number < b && b > (/a\\/*b/.test(\"ab\") ? 0 : 1); const \u{0430} = ok ? 42 : 0; return \u{0430}; }\n// */\n",
        ] {
            let roles = classify_source_bytes_for_lang(probe, SourceLang::Js);
            let rep = audit_invisible_characters("r34.js", probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in R34 lexical probe:\n{probe}"
            );
        }
        let nested_asi_js = "let box: Array<Array<number>>\nfunction after_nested(): number { return 1; }\nlet u: number | Readonly<Array<number>>\nfunction main(): number { return after_nested(); }\n";
        let nested_roles = classify_source_bytes_for_lang(nested_asi_js, SourceLang::Js);
        let (nfns, _) = extract_js_top_outline_with_fields(nested_asi_js, &nested_roles);
        assert_eq!(nfns, vec!["after_nested".to_string(), "main".to_string()]);

        // 4. `[R34-A-CRIT-01]`, `[R34-B-CRIT-01]`, & `[R34-A-HIGH-01]`:
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R34: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `[R34-A-CRIT-01]`: Swapped coordinate orientation (`(f x1 y2) = (f x2 y1)` vs `x1 = x2`)!
                MetaTheoremSpec {
                    id: "POC_R34_SYM_INJ_SWAPPED_COORDS",
                    title: "Swapped conclusion-vs-premise coordinate orientation in symmetric injectivity",
                    logic: "QF_BV",
                    declarations: "(declare-const tag1 (_ BitVec 8))\n(declare-const pay1 (_ BitVec 32))\n(declare-const tag2 (_ BitVec 8))\n(declare-const pay2 (_ BitVec 32))\n(define-fun valid_frame ((t (_ BitVec 8)) (p (_ BitVec 32))) Bool (or (and (bvult t #xff) (= p ((_ zero_extend 24) t))) (and (= t #xff) (bvuge p #x000000ff))))\n(define-fun mix_val ((t (_ BitVec 8)) (p (_ BitVec 32))) (_ BitVec 40) (concat t p))\n",
                    premises: vec![
                        ("p_v1", "(valid_frame tag1 pay2)"),
                        ("p_v2", "(valid_frame tag2 pay1)"),
                        ("p_eq", "(= (mix_val tag1 pay2) (mix_val tag2 pay1))"),
                    ],
                    lhs_expr: "tag1",
                    rhs_expr: "tag2",
                    branch_guards: vec![("s", "(bvult tag1 #xff)"), ("l", "(= tag1 #xff)")],
                    live_rust_check: ok_rust,
                },
                // `[R34-B-CRIT-01]`: Unpaired extra `0`-arity constant constraining `pay1 = pay2`!
                MetaTheoremSpec {
                    id: "POC_R34_SYM_INJ_EXTRA_UNPAIRED_CONST",
                    title: "Extra unpaired 0-arity constant collapsing 5-byte payload collision",
                    logic: "QF_BV",
                    declarations: "(declare-const tag1 (_ BitVec 8))\n(declare-const pay1 (_ BitVec 32))\n(declare-const tag2 (_ BitVec 8))\n(declare-const pay2 (_ BitVec 32))\n(declare-const pin (_ BitVec 32))\n(define-fun valid_frame ((t (_ BitVec 8)) (p (_ BitVec 32))) Bool (or (and (bvult t #xff) (= p ((_ zero_extend 24) t))) (and (= t #xff) (bvuge p #x000000ff))))\n(define-fun frame_val ((t (_ BitVec 8)) (p (_ BitVec 32))) (_ BitVec 32) (ite (bvult t #xff) ((_ zero_extend 24) t) #x000000ff))\n",
                    premises: vec![
                        ("p_v1", "(valid_frame tag1 pay1)"),
                        ("p_v2", "(valid_frame tag2 pay2)"),
                        ("p_pin", "(and (= pay1 pin) (= pay2 pin))"),
                        ("p_eq", "(= (frame_val tag1 pay1) (frame_val tag2 pay2))"),
                    ],
                    lhs_expr: "(concat tag1 pay1)",
                    rhs_expr: "(concat tag2 pay2)",
                    branch_guards: vec![("s", "(bvult tag1 #xff)"), ("l", "(= tag1 #xff)")],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-34 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_symmetric_four_way_source_byte_identity_gates() {
        use babel_js_roundtrip_verify::{TargetOriginRoundtripPairInput, VerifierDoor};

        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();

        // Rich source exercising BOM, CRLF, comments, closures, mutable cells, records, arrays, and `-0.0`:
        let js_crlf_bom = b"\xEF\xBB\xBF// Header comment\r\n/* Block comment */\r\ntype Acc = { base: number };\r\nfunction makeAdder(seed: number): (d: number) => number {\r\n    let cur: number = seed;\r\n    return (d: number): number => {\r\n        cur = cur + d;\r\n        return cur;\r\n    };\r\n}\r\nfunction main(): number {\r\n    const acc: Acc = { base: -0.0 };\r\n    const add: (d: number) => number = makeAdder(40);\r\n    console.log(\"sum\");\r\n    return add(2) + acc.base;\r\n}\r\n";

        // 1. `JS -> C++20 -> JS` & `JS -> C# 13 -> JS` byte-identical (`[u8] == [u8]`):
        let cpp_art = convert_js_to_cpp_roundtrip(js_crlf_bom, z3_ref).expect("JS -> C++20");
        let cs_art = convert_js_to_csharp_roundtrip(js_crlf_bom, z3_ref).expect("JS -> C# 13");
        assert_eq!(
            reverse_cpp_to_js(&cpp_art, z3_ref).expect("C++20 -> JS"),
            js_crlf_bom
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_art, z3_ref).expect("C# 13 -> JS"),
            js_crlf_bom
        );

        // 2. `BJR1 C++20 -> JS -> C++20` & `BJR1 C# 13 -> JS -> C# 13` byte-identical (`[u8] == [u8]`):
        let js_from_bjr_cpp =
            convert_cpp_to_js_roundtrip(cpp_art.as_bytes(), z3_ref).expect("BJR1 C++20 -> JS");
        assert_eq!(js_from_bjr_cpp.as_slice(), js_crlf_bom);
        assert_eq!(
            reverse_js_to_cpp(&js_from_bjr_cpp, z3_ref).expect("JS -> BJR1 C++20"),
            cpp_art.as_bytes()
        );
        let js_from_bjr_cs =
            convert_csharp_to_js_roundtrip(cs_art.as_bytes(), z3_ref).expect("BJR1 C# 13 -> JS");
        assert_eq!(js_from_bjr_cs.as_slice(), js_crlf_bom);
        assert_eq!(
            reverse_js_to_csharp(&js_from_bjr_cs, z3_ref).expect("JS -> BJR1 C# 13"),
            cs_art.as_bytes()
        );

        // 3. Native/footer-less `C++20 -> JS -> C++20` & `C# 13 -> JS -> C# 13` byte-identical
        //    across both LF and BOM+CRLF+commented sources, plus tamper rejection!
        let cpp_env = split_and_parse_footer(&cpp_art).unwrap();
        let cs_env = split_and_parse_footer(&cs_art).unwrap();
        for (cpp_src_str, cs_src_str) in [
            (cpp_env.live_body.clone(), cs_env.live_body.clone()),
            (
                format!(
                    "\u{FEFF}// Native C++20 header\r\n{}",
                    cpp_env.live_body.replace('\n', "\r\n")
                ),
                format!(
                    "\u{FEFF}// Native C# 13 header\r\n{}",
                    cs_env.live_body.replace('\n', "\r\n")
                ),
            ),
        ] {
            let orig_cpp = cpp_src_str.as_bytes();
            let orig_cs = cs_src_str.as_bytes();
            let js_from_cpp =
                convert_cpp_to_js_roundtrip(orig_cpp, z3_ref).expect("native C++20 -> JS");
            let js_from_cs =
                convert_csharp_to_js_roundtrip(orig_cs, z3_ref).expect("native C# 13 -> JS");
            let rec_cpp = reverse_js_to_cpp(&js_from_cpp, z3_ref).expect("JS -> native C++20");
            let rec_cs = reverse_js_to_csharp(&js_from_cs, z3_ref).expect("JS -> native C# 13");
            assert_eq!(rec_cpp.as_slice(), orig_cpp);
            assert_eq!(rec_cs.as_slice(), orig_cs);

            let js_cpp_s = std::str::from_utf8(&js_from_cpp).unwrap();
            let js_cs_s = std::str::from_utf8(&js_from_cs).unwrap();
            let js_cpp_e = split_and_parse_footer(js_cpp_s).unwrap();
            let js_cs_e = split_and_parse_footer(js_cs_s).unwrap();
            VerifierDoor::verify_target_origin_roundtrip_pair(
                &TargetOriginRoundtripPairInput {
                    rel_path: "sym_target_origin",
                    orig_cpp,
                    orig_cs,
                    emitted_js_from_cpp: js_cpp_s,
                    emitted_js_from_cs: js_cs_s,
                    recovered_cpp_from_js: &rec_cpp,
                    recovered_cs_from_js: &rec_cs,
                    reemitted_js_from_cpp_live_body: &js_cpp_e.live_body,
                    reemitted_js_from_cs_live_body: &js_cs_e.live_body,
                },
                None,
            )
            .expect("VerifierDoor must accept byte-identical C++/C# target-origin pair");

            // Any 1-byte mutation to live JS in `js_from_cpp` or `js_from_cs` MUST be rejected!
            let tampered_js_cpp = js_cpp_s.replacen("40", "41", 1);
            assert!(reverse_js_to_cpp(tampered_js_cpp.as_bytes(), z3_ref).is_err());
            let tampered_js_cs = js_cs_s.replacen("40", "41", 1);
            assert!(reverse_js_to_csharp(tampered_js_cs.as_bytes(), z3_ref).is_err());
        }
    }

    #[test]
    fn test_round35_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::{
            extract_js_top_outline_with_fields, split_and_parse_footer,
            verify_outline_and_coverage_floor,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };
        use babel_js_roundtrip_verify::{RoundtripUnitInput, VerifierDoor};

        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();

        // 1. `[R35-A-HIGH-01]` & `[R35-A-HIGH-03]`: True-positive completeness + 4-direction byte-identity!
        //    - Parenthesized function type alias `type Consumer = ({ x: number })\n => number;`
        //    - Nested sibling empty arrays `[[], [[], [1]]]` & `[[], true ? [] : [1]]`
        //    - Nominal record alias anchoring (`Point` vs `Vec2`) across `===`, `?:`, `ArrayLit`, & `RecordLit`!
        let r35_tp_js = b"type Consumer = ({ x: number })\n  => number;\ntype Point = { x: number, y: number };\ntype Vec2 = { x: number, y: number };\ntype WrapVec = { v: Vec2 };\nfunction main(): number {\n  let f: Consumer = (p: { x: number }): number => { return p.x; };\n  let arr1: Array<Array<Array<number>>> = [[], [[], [1]]];\n  let arr2: Array<Array<number>> = [[], true ? [] : [1]];\n  let p: Vec2 = { x: 1, y: 2 };\n  let eq1: boolean = { x: 1, y: 2 } === (true ? p : { x: 3, y: 4 });\n  let eq2: boolean = [{ x: 1, y: 2 }] === [p, { x: 3, y: 4 }];\n  let eq3: boolean = { v: { x: 1, y: 2 } } === { v: p };\n  return f({ x: 40 }) + arr1.length + (eq1 || eq2 || eq3 ? 99 : 0) + (arr2.length === 2 ? 0 : 1);\n}\n";
        let cpp_tp = convert_js_to_cpp_roundtrip(r35_tp_js, z3_ref).expect("r35_tp_js -> C++20");
        let cs_tp = convert_js_to_csharp_roundtrip(r35_tp_js, z3_ref).expect("r35_tp_js -> C# 13");
        let rec_cpp_tp = reverse_cpp_to_js(&cpp_tp, z3_ref).expect("r35 C++ -> JS");
        let rec_cs_tp = reverse_csharp_to_js(&cs_tp, z3_ref).expect("r35 C# -> JS");
        assert_eq!(rec_cpp_tp.as_slice(), r35_tp_js);
        assert_eq!(rec_cs_tp.as_slice(), r35_tp_js);
        let cross_cpp_tp =
            convert_js_to_cpp_roundtrip(&rec_cs_tp, z3_ref).expect("r35 diamond -> C++");
        let cpp_env_tp = split_and_parse_footer(&cpp_tp).unwrap();
        let cs_env_tp = split_and_parse_footer(&cs_tp).unwrap();
        VerifierDoor::verify_roundtrip_bundle(
            &RoundtripUnitInput {
                rel_path: "r35_tp.js",
                orig_js: r35_tp_js,
                emitted_cpp: &cpp_tp,
                emitted_cs: &cs_tp,
                recovered_js_from_cpp: &rec_cpp_tp,
                recovered_js_from_cs: &rec_cs_tp,
                reemitted_cpp_live_body: &cpp_env_tp.live_body,
                reemitted_cs_live_body: &cs_env_tp.live_body,
                cross_target_cpp_from_cs: &cross_cpp_tp,
            },
            None,
        )
        .expect(
            "VerifierDoor must accept parenthesized function type alias & nominal peer-hint JS",
        );

        // 2. `[R35-B-MED-01]`: `parse_emitted_csharp_to_mir` rejects missing `fn_main`!
        let missing_fn_main_cs = format!(
            "{CSHARP_RUNTIME_HEADER}public static class BabelJsProgram {{\n    public static int Main() {{\n        double ret = fn_main();\n        Console.WriteLine(\"__RETURN__:\" + ((ret == 0.0 && double.IsNegativeInfinity(1.0 / ret)) ? \"-0\" : JsRt.FmtNum(ret)));\n        return 0;\n    }}\n}}\n"
        );
        assert!(parse_emitted_csharp_to_mir(&missing_fn_main_cs).is_err());

        // 3. `[R35-A-HIGH-02]`, `[R35-B-CRIT-02]`, & `[R35-B-CRIT-03]`:
        for js_probe in [
            "type a = number;\nconst b = 1, c = 2;\nconst ok = 0 as number | a < b ? 1 : c > (/a\\/*b/.test(\"ab\") ? 0 : 1);\nconst \u{0430} = ok;\nfunction main() { return \u{0430}; }\n// */\n",
            "const as = { Box: 1 };\nconst y = 2;\nconst r = as.Box < y > /[/*]/.test(\"*\");\nconst \u{0430} = r ? 42 : 0;\nconst z = /[*/]/;\nfunction main() { return \u{0430}; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(js_probe, SourceLang::Js);
            let rep = audit_invisible_characters("r35.js", js_probe, &roles, false);
            assert!(
                !rep.violations.is_empty(),
                "Missed Cyrillic homoglyph in R35 lexical probe:\n{js_probe}"
            );
        }
        let tern_fn_expr_js = "a ? x : d < b ? 1 : c >\nfunction hidden() { return 1; }\nlet neg_u: -1 | Array<number>\nfunction after_neg(): number { return 1; }\nlet qual_o: ns.object<number>\nfunction main(): number { return after_neg(); }\n";
        let tern_roles = classify_source_bytes_for_lang(tern_fn_expr_js, SourceLang::Js);
        let (tfns, _) = extract_js_top_outline_with_fields(tern_fn_expr_js, &tern_roles);
        assert_eq!(tfns, vec!["after_neg".to_string(), "main".to_string()]);

        let box_js =
            "type Box = { x: number, y: number };\nfunction helper(b: Box): number { return b.x; }\nfunction main(): number { return 42; }\n";
        let box_roles = classify_source_bytes_for_lang(box_js, SourceLang::Js);
        let good_cpp = "#pragma STDC FP_CONTRACT OFF\nstruct Rec_Box { double f_x; double f_y; explicit Rec_Box(double p_x, double p_y) : f_x(p_x), f_y(p_y) {} };\ndouble fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n";
        let good_cs = "public sealed class Rec_Box { public double f_x; public double f_y; public Rec_Box(double p_x, double p_y) { this.f_x = p_x; this.f_y = p_y; } }\npublic static class BabelJsProgram { public static double fn_helper(Rec_Box b) { return b.f_x; } public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n";
        assert!(
            verify_outline_and_coverage_floor(box_js, &box_roles, good_cpp, good_cs, false).is_ok()
        );
        for bad_cpp in [
            "struct Rec_Box { double f_x; std::type_identity_t<double()> f_y; };\ndouble fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n",
            "struct Rec_Box { double f_x; std::type_identity_t<const double> f_y; };\ndouble fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n",
            "struct Rec_Box { double f_x; double f_y; };\nstruct Decoy { double fn_helper(Rec_Box b); };\ndouble Decoy::fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n",
        ] {
            assert!(
                verify_outline_and_coverage_floor(box_js, &box_roles, bad_cpp, good_cs, false).is_err(),
                "Falsely accepted R35 C++ outline spoof: {bad_cpp}"
            );
        }
        let bad_cs_decoy = "public sealed class Rec_Box { public double f_x; public double f_y; public Rec_Box(double p_x, double p_y) { this.f_x = p_x; this.f_y = p_y; } }\nclass DeadDecoy { public static double fn_helper(Rec_Box b) { return b.f_x; } public static int Main(int u) { _ = BabelJsProgram.fn_main(); return u; } }\npublic static class BabelJsProgram { public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n";
        assert!(verify_outline_and_coverage_floor(
            box_js,
            &box_roles,
            good_cpp,
            bad_cs_decoy,
            false
        )
        .is_err());

        // 4. `[R35-A-CRIT-01]`, `[R35-B-CRIT-01]`, & `[R35-B-HIGH-01]`:
        if let Some(z3_bin) = z3_ref {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                let rep = verify_4gate_smt_meta_theorem(z3_bin, sp, None)
                    .unwrap_or_else(|e| panic!("Legitimate {} failed in R35: {e}", sp.id));
                assert!(rep.passed);
            }
            fn ok_rust() -> Result<(), String> {
                Ok(())
            }
            for bad_spec in [
                // `[R35-A-CRIT-01]` Vector A: Parameterized `valid_frame` capturing free `tag1` & `tag2`!
                MetaTheoremSpec {
                    id: "POC_R35_A_FREE_CAPTURE_IN_DEFINE_FUN",
                    title: "Sabotaged RT_Z02 capturing free tag1/tag2 inside valid_frame",
                    logic: "QF_BV",
                    declarations: "(declare-const tag1 (_ BitVec 8))\n(declare-const tag2 (_ BitVec 8))\n(declare-const pay1 (_ BitVec 32))\n(declare-const pay2 (_ BitVec 32))\n(define-fun valid_frame ((t (_ BitVec 8)) (p (_ BitVec 32))) Bool (or (and (bvult t #xff) (= p ((_ zero_extend 24) t))) (and (= t #xff) (= tag1 tag2))))\n(define-fun frame_val ((t (_ BitVec 8)) (p (_ BitVec 32))) (_ BitVec 32) (ite (= t #xff) p ((_ zero_extend 24) t)))\n",
                    premises: vec![
                        ("p_v1", "(valid_frame tag1 pay1)"),
                        ("p_v2", "(valid_frame tag2 pay2)"),
                        ("p_same_val", "(= (frame_val tag1 pay1) (frame_val tag2 pay2))"),
                    ],
                    lhs_expr: "tag1",
                    rhs_expr: "tag2",
                    branch_guards: vec![
                        ("s", "(and (bvult tag1 #xff) (bvult tag2 #xff))"),
                        ("l", "(and (= tag1 #xff) (= tag2 #xff))"),
                    ],
                    live_rust_check: ok_rust,
                },
                // `[R35-B-CRIT-01]`: `0`-arity `sneaky_parity` hiding cross-side `(bvand tag1 #x01) = (bvand tag2 #x01)`!
                MetaTheoremSpec {
                    id: "POC_R35_B_ZERO_ARITY_CROSS_SIDE_DEFINE_FUN",
                    title: "0-arity define-fun smuggling cross-side parity equality",
                    logic: "QF_BV",
                    declarations: "(declare-const tag1 (_ BitVec 8))\n(declare-const tag2 (_ BitVec 8))\n(declare-const pay1 (_ BitVec 32))\n(declare-const pay2 (_ BitVec 32))\n(define-fun valid_frame ((t (_ BitVec 8)) (p (_ BitVec 32))) Bool (or (and (bvult t #xff) (= p ((_ zero_extend 24) t))) (and (= t #xff) (bvuge p #x000000ff))))\n(define-fun frame_val ((t (_ BitVec 8)) (p (_ BitVec 32))) (_ BitVec 32) (ite (bvult t #xff) ((_ zero_extend 24) (bvand t #xfe)) p))\n(define-fun sneaky_parity () Bool (= (bvand tag1 #x01) (bvand tag2 #x01)))\n",
                    premises: vec![
                        ("p_v1", "(valid_frame tag1 pay1)"),
                        ("p_v2", "(valid_frame tag2 pay2)"),
                        ("p_same", "(= (frame_val tag1 pay1) (frame_val tag2 pay2))"),
                        ("p_sneaky", "sneaky_parity"),
                    ],
                    lhs_expr: "tag1",
                    rhs_expr: "tag2",
                    branch_guards: vec![("s", "(bvult tag1 #xff)"), ("l", "(= tag1 #xff)")],
                    live_rust_check: ok_rust,
                },
                // `[R35-B-HIGH-01]`: Correlated premise (`c == b`) masking swapped `#x01`/`#x02` flag packing!
                MetaTheoremSpec {
                    id: "POC_R35_B_CORRELATED_BOOL_PROJECTIONS",
                    title: "Swapped #x01/#x02 flag bits masked by correlated premise",
                    logic: "QF_BV",
                    declarations: "(declare-const header_byte (_ BitVec 8))\n(define-fun pack_flags ((c Bool) (b Bool) (x Bool)) (_ BitVec 8) (bvor (bvor (ite c #x02 #x00) (ite b #x01 #x00)) (ite x #x04 #x00)))\n(define-fun u_c ((f (_ BitVec 8))) Bool (distinct (bvand f #x01) #x00))\n(define-fun u_b ((f (_ BitVec 8))) Bool (distinct (bvand f #x02) #x00))\n(define-fun u_x ((f (_ BitVec 8))) Bool (distinct (bvand f #x04) #x00))\n",
                    premises: vec![(
                        "p_corr",
                        "(and (= (bvand header_byte #xf8) #x00) (= (u_c header_byte) (u_b header_byte)))",
                    )],
                    lhs_expr: "(pack_flags (u_c header_byte) (u_b header_byte) (u_x header_byte))",
                    rhs_expr: "header_byte",
                    branch_guards: vec![
                        ("b0", "(= header_byte #x00)"),
                        ("b7", "(= header_byte #x07)"),
                    ],
                    live_rust_check: ok_rust,
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-35 vacuous SMT spec {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_rc20_fma_contraction_four_way_and_four_direction_byte_identity() {
        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();
        let fma_js = "\u{FEFF}// IEEE-754 unfused two-rounding FMA probe (RC-20)\r\nfunction fma_probe(a: number, b: number, c: number): number {\r\n    return a * b + c;\r\n}\r\nfunction main(): number {\r\n    const eps: number = 0.000000000931322574615478515625;\r\n    return fma_probe(1 + eps, 1 - eps, -1);\r\n}\r\n";

        // 1. All 4 directions preserve exact source bytes (`[u8] == [u8]`)!
        let cpp_from_js = convert_js_to_cpp_roundtrip(fma_js.as_bytes(), z3_ref)
            .expect("FMA probe JS -> C++20 must pass");
        assert!(cpp_from_js.contains("#pragma STDC FP_CONTRACT OFF\n"));
        let cs_from_js = convert_js_to_csharp_roundtrip(fma_js.as_bytes(), z3_ref)
            .expect("FMA probe JS -> C# 13 must pass");
        assert_eq!(
            reverse_cpp_to_js(&cpp_from_js, z3_ref).unwrap().as_slice(),
            fma_js.as_bytes()
        );
        assert_eq!(
            reverse_csharp_to_js(&cs_from_js, z3_ref)
                .unwrap()
                .as_slice(),
            fma_js.as_bytes()
        );
        let js_from_cpp = convert_cpp_to_js_roundtrip(cpp_from_js.as_bytes(), z3_ref).unwrap();
        let js_from_cs = convert_csharp_to_js_roundtrip(cs_from_js.as_bytes(), z3_ref).unwrap();
        assert_eq!(
            reverse_js_to_cpp(&js_from_cpp, z3_ref).unwrap().as_slice(),
            cpp_from_js.as_bytes()
        );
        assert_eq!(
            reverse_js_to_csharp(&js_from_cs, z3_ref)
                .unwrap()
                .as_slice(),
            cs_from_js.as_bytes()
        );

        // 2. Live 4-way execution (`Node.js` == `JS-MIR` == `Clang++ -O2` == `.NET 9` == `"0"`)!
        let clean_js = fma_js.trim_start_matches('\u{FEFF}').replace("\r\n", "\n");
        let parsed = parse_program(&clean_js).unwrap();
        typecheck_program(&parsed).unwrap();
        let mir = lower_to_mir(&parsed).unwrap();
        let mir_snap = crate::ir::interpret_mir(&mir, crate::ir::EvalConfig::default());
        assert_eq!(mir_snap.return_val.as_deref(), Some("0"));
        let tmp = std::env::temp_dir().join("babel_js_rc20_fma_four_way");
        let _ = std::fs::remove_dir_all(&tmp);
        if let Some(node_b) = crate::backend::find_node() {
            let s_node = crate::backend::run_on_nodejs(&node_b, &parsed, &tmp, "fma").unwrap();
            assert_eq!(s_node.return_val.as_deref(), Some("0"));
        }
        if let Some((cpp_b, _)) = crate::backend::find_cpp_compiler() {
            let (_, s_cpp) =
                crate::backend::compile_and_run_cpp(&cpp_b, &mir, &tmp, "fma").unwrap();
            assert_eq!(s_cpp.return_val.as_deref(), Some("0"));
        }
        if let Some((dotnet_b, _)) = crate::backend::find_dotnet() {
            let (_, s_cs) =
                crate::backend::compile_and_run_csharp(&dotnet_b, &mir, &tmp, "fma").unwrap();
            assert_eq!(s_cs.return_val.as_deref(), Some("0"));
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_round36_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::net_outline::{
            split_and_parse_footer, verify_outline_and_coverage_floor,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };
        use babel_js_roundtrip_verify::{
            RoundtripUnitInput, TargetOriginRoundtripPairInput, VerifierDoor,
        };

        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();

        // 1. `[R36-B-CRIT-01]`: `tier=baseline` `BJR1`-sealed `.cpp` & `.cs` preserve exact `[u8] == [u8]`
        //    under `C++20 -> JS -> C++20` and `C# 13 -> JS -> C# 13` even when `z3_path = Some(...)`!
        let unfold_js = b"function main(): number {\n    return 10 + 20;\n}\n";
        let base_cpp_bytes = convert_js_to_cpp_roundtrip(unfold_js, None)
            .unwrap()
            .into_bytes();
        let base_cs_bytes = convert_js_to_csharp_roundtrip(unfold_js, None)
            .unwrap()
            .into_bytes();
        let mid_js_cpp = convert_cpp_to_js_roundtrip(&base_cpp_bytes, z3_ref).unwrap();
        let rec_base_cpp = reverse_js_to_cpp(&mid_js_cpp, z3_ref).unwrap();
        assert_eq!(rec_base_cpp, base_cpp_bytes);
        let mid_js_cs = convert_csharp_to_js_roundtrip(&base_cs_bytes, z3_ref).unwrap();
        let rec_base_cs = reverse_js_to_csharp(&mid_js_cs, z3_ref).unwrap();
        assert_eq!(rec_base_cs, base_cs_bytes);

        // 2. `[R36-A-CRIT-02]` & `[R36-B-LOW-01]`: Internal comments inside `fn_main()`, leading comment
        //    containing `using System;` / `#pragma`, UTF-8 BOM directly before `#pragma STDC FP_CONTRACT OFF`,
        //    and CRLF all pass `paste-back`, `VerifierDoor`, and `[u8] == [u8]` round-trip!
        let clean_cpp_env =
            split_and_parse_footer(&convert_js_to_cpp_roundtrip(unfold_js, z3_ref).unwrap())
                .unwrap();
        let clean_cs_env =
            split_and_parse_footer(&convert_js_to_csharp_roundtrip(unfold_js, z3_ref).unwrap())
                .unwrap();
        let bom_line1_cpp = format!(
            "\u{FEFF}{}",
            clean_cpp_env.live_body.replacen(
                "double fn_main() {\n",
                "/* header mention: #pragma STDC FP_CONTRACT OFF */\ndouble fn_main() {\n    // internal body comment\n",
                1
            )
        )
        .replace('\n', "\r\n");
        let bom_comment_cs = format!(
            "\u{FEFF}/* note: using System; */\r\n{}",
            clean_cs_env
                .live_body
                .replacen(
                    "public static double fn_main() {\n",
                    "public static double fn_main() {\n        /* inline block */ // trailing\n",
                    1
                )
                .replace('\n', "\r\n")
        );
        let pb_cpp_js = paste_back_cpp_to_js(&bom_line1_cpp)
            .expect("paste_back_cpp_to_js must handle BOM + CRLF + internal comments");
        let pb_cs_js = paste_back_csharp_to_js(&bom_comment_cs)
            .expect("paste_back_csharp_to_js must handle BOM + CRLF + internal comments");
        assert_eq!(pb_cpp_js, pb_cs_js);
        let bjc_js = convert_cpp_to_js_roundtrip(bom_line1_cpp.as_bytes(), z3_ref).unwrap();
        let bjn_js = convert_csharp_to_js_roundtrip(bom_comment_cs.as_bytes(), z3_ref).unwrap();
        let rec_cpp_bom = reverse_js_to_cpp(&bjc_js, z3_ref).unwrap();
        let rec_cs_bom = reverse_js_to_csharp(&bjn_js, z3_ref).unwrap();
        assert_eq!(rec_cpp_bom.as_slice(), bom_line1_cpp.as_bytes());
        assert_eq!(rec_cs_bom.as_slice(), bom_comment_cs.as_bytes());
        let bjc_str = std::str::from_utf8(&bjc_js).unwrap();
        let bjn_str = std::str::from_utf8(&bjn_js).unwrap();
        let verdict_to = VerifierDoor::verify_target_origin_roundtrip_pair(
            &TargetOriginRoundtripPairInput {
                rel_path: "bom_internal_comments",
                orig_cpp: bom_line1_cpp.as_bytes(),
                orig_cs: bom_comment_cs.as_bytes(),
                emitted_js_from_cpp: bjc_str,
                emitted_js_from_cs: bjn_str,
                recovered_cpp_from_js: &rec_cpp_bom,
                recovered_cs_from_js: &rec_cs_bom,
                reemitted_js_from_cpp_live_body: &pb_cpp_js,
                reemitted_js_from_cs_live_body: &pb_cs_js,
            },
            None,
        )
        .expect("VerifierDoor must accept BOM + CRLF + internal-comment target-origin pair");
        assert!(verdict_to.invisible.has_initial_bom);

        // `lex_target_lossless_cst` handles C++20 `1'000.0`, `R"delim(...)delim"`, C# `@$"..."`, and `"""..."""`!
        assert!(
            lex_target_lossless_cst(b"double x = 1'000.0; auto s = R\"d(a\"b)d\";\n", false)
                .is_ok()
        );
        assert!(lex_target_lossless_cst(
            b"string a = @$\"x\"; string b = \"\"\"raw\"\"\";\n",
            true
        )
        .is_ok());

        // 3. `[R36-A-HIGH-01]` & `[R36-B-CRIT-02]`: Reject headerless no-pragma C++, late `#pragma`,
        //    `Decoy:: fn_helper` space-after-`::`, generic `FakeEntry<T>`, and `private static fn_helper`!
        let box_js =
            "type Box = { x: number };\nfunction helper(b: Box): number { return b.x; }\nfunction main(): number { return 42; }\n";
        let box_roles = babel_js_roundtrip_verify::invisible::classify_source_bytes_for_lang(
            box_js,
            babel_js_roundtrip_verify::invisible::SourceLang::Js,
        );
        let valid_cpp = "#pragma STDC FP_CONTRACT OFF\nstruct Rec_Box { double f_x; };\ndouble fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n";
        let valid_cs = "public sealed class Rec_Box { public double f_x; }\npublic static class BabelJsProgram { public static double fn_helper(Rec_Box b) { return b.f_x; } public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n";
        assert!(
            verify_outline_and_coverage_floor(box_js, &box_roles, valid_cpp, valid_cs, false)
                .is_ok()
        );
        for bad_cpp in [
            "struct Rec_Box { double f_x; };\ndouble fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n",
            "struct Rec_Box { double f_x; };\ndouble fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n#pragma STDC FP_CONTRACT OFF\n",
            "#pragma STDC FP_CONTRACT OFF\nstruct Rec_Box { double f_x; };\nstruct Decoy { double fn_helper(Rec_Box b); };\ndouble Decoy:: fn_helper(Rec_Box b) { return b.f_x; }\ndouble fn_main() { return 42.0; }\nint main() { return (int)fn_main(); }\n",
        ] {
            assert!(
                verify_outline_and_coverage_floor(box_js, &box_roles, bad_cpp, valid_cs, false)
                    .is_err(),
                "Falsely accepted R36 C++ outline probe:\n{bad_cpp}"
            );
        }
        for bad_cs in [
            "public sealed class Rec_Box { public double f_x; }\npublic static class FakeEntry<T> { public static double fn_helper(Rec_Box b) { return b.f_x; } public static double fn_main() { return 0.0; } public static int Main() { _ = fn_main(); return 0; } }\npublic static class BabelJsProgram { public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n",
            "public sealed class Rec_Box { public double f_x; }\npublic static class BabelJsProgram { private static double fn_helper(Rec_Box b) { return b.f_x; } public static double fn_main() { return 42.0; } public static int Main() { _ = fn_main(); return 0; } }\n",
        ] {
            assert!(
                verify_outline_and_coverage_floor(box_js, &box_roles, valid_cpp, bad_cs, false)
                    .is_err(),
                "Falsely accepted R36 C# outline probe:\n{bad_cs}"
            );
        }

        // 4. `[R36-B-CRIT-05]`: 1-token dummy `BJR1` payload rejected by `VerifierDoor`!
        let dummy_payload: Vec<u8> = vec![
            b'B', b'J', b'R', b'1', 0x00, 0x00, 0x01, 0x00, 0x80, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
            0x00,
        ];
        let dummy_seal = RoundtripSealInputs {
            js_sha256: sha256_bytes(unfold_js),
            live_target_sha256: sha256_bytes(clean_cpp_env.live_body.as_bytes()),
            payload_sha256: sha256_bytes(&dummy_payload),
            target_lang: "cpp20".to_string(),
            opt_tier: clean_cpp_env.opt_tier.clone(),
            allowed_axioms: Vec::new(),
            crlf_mode: false,
            has_bom: false,
            validator_logic_version: 2,
        }
        .compute_seal_sha256()
        .unwrap();
        let spoof_dummy_cpp = format_roundtrip_artifact(
            &clean_cpp_env.live_body,
            "cpp20",
            &clean_cpp_env.opt_tier,
            &dummy_seal,
            &dummy_payload,
        );
        let clean_cs_full = convert_js_to_csharp_roundtrip(unfold_js, z3_ref).unwrap();
        assert!(VerifierDoor::verify_roundtrip_bundle(
            &RoundtripUnitInput {
                rel_path: "dummy.js",
                orig_js: unfold_js,
                emitted_cpp: &spoof_dummy_cpp,
                emitted_cs: &clean_cs_full,
                recovered_js_from_cpp: unfold_js,
                recovered_js_from_cs: unfold_js,
                reemitted_cpp_live_body: &clean_cpp_env.live_body,
                reemitted_cs_live_body: &clean_cs_env.live_body,
                cross_target_cpp_from_cs: &spoof_dummy_cpp,
            },
            None,
        )
        .is_err());

        // 5. `[R36-B-CRIT-03]`: Lexical-vs-dynamic scope shadowing in `define-fun` rejected by Z3 meta-gate!
        if let Some(z3_bin) = z3_ref {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            let shadowed_spec = MetaTheoremSpec {
                id: "POC_R36_SHADOWED_ZERO_ARITY_LOSSY_INJECTIVITY",
                title: "Formal parameter b shadowing 0-arity leak_b capturing global b",
                logic: "QF_BV",
                declarations: "(declare-const a (_ BitVec 8))\n(declare-const b (_ BitVec 8))\n(define-fun leak_b () (_ BitVec 16) (concat #x00 b))\n(define-fun lossy_enc ((b (_ BitVec 8))) (_ BitVec 16) (ite (= (concat #x00 b) leak_b) #x0001 #x0000))\n",
                premises: vec![("p_same_enc", "(= (lossy_enc a) (lossy_enc b))")],
                lhs_expr: "a",
                rhs_expr: "b",
                branch_guards: vec![
                    ("zero_case", "(= a #x00)"),
                    ("nonzero_case", "(distinct a #x00)"),
                ],
                live_rust_check: || Ok(()),
            };
            assert!(verify_4gate_smt_meta_theorem(z3_bin, &shadowed_spec, None).is_err());
        }
    }

    #[test]
    fn test_round37_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::net_outline::split_and_parse_footer;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };
        use babel_js_roundtrip_verify::{
            RoundtripUnitInput, TargetOriginRoundtripPairInput, VerifierDoor,
        };

        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();

        // 1. `[R37-A-HIGH-01]`: Multi-line `/* ...\n... */` & inline `/* ... */` comments before code
        //    inside headers, `Rec_Box` structs/classes, `fn_helper` synthetic `return 0.0;`, and `main()` / `Main()`
        //    all decompile cleanly AND preserve `[u8] == [u8]` across `C++20 <=> JS` and `C# 13 <=> JS`!
        let rec_fn_js = b"type Box = { x: number };\nfunction helper(b: Box): number {\n    if (b.x > 0) {\n        return b.x;\n    } else {\n        return 0;\n    }\n}\nfunction main(): number {\n    let b: Box = { x: 42 };\n    return helper(b);\n}\n";
        let base_cpp_env =
            split_and_parse_footer(&convert_js_to_cpp_roundtrip(rec_fn_js, z3_ref).unwrap())
                .unwrap();
        let base_cs_env =
            split_and_parse_footer(&convert_js_to_csharp_roundtrip(rec_fn_js, z3_ref).unwrap())
                .unwrap();
        let rich_comment_cpp = format!(
            "\u{FEFF}/* multi-line\n   prelude comment */ {}",
            base_cpp_env
                .live_body
                .replacen(
                    "double f_x;\n",
                    "/* field\n       doc */ double f_x; /* inline */\n",
                    1
                )
                .replacen(
                    "    return 0.0;\n",
                    "    /* synthetic\n       trailer */ return 0.0;\n",
                    1
                )
                .replacen(
                    "int main() {\n    double ret = fn_main();\n",
                    "int main() {\n    /* entry\n       banner */ double ret = fn_main();\n",
                    1
                )
        )
        .replace('\n', "\r\n");
        let rich_comment_cs = format!(
            "\u{FEFF}/* multi-line\n   header comment */ {}",
            base_cs_env
                .live_body
                .replacen(
                    "public double f_x;\n",
                    "/* cs field\n       doc */ public double f_x; /* inline */\n",
                    1
                )
                .replacen(
                    "        return 0.0;\n",
                    "        /* cs synthetic\n           trailer */ return 0.0;\n",
                    1
                )
                .replacen(
                    "public static int Main() {\n        double ret = fn_main();\n",
                    "public static int Main() {\n        /* cs entry\n           banner */ double ret = fn_main();\n",
                    1
                )
        )
        .replace('\n', "\r\n");

        let pb_cpp = paste_back_cpp_to_js(&rich_comment_cpp)
            .expect("R37-A-HIGH-01: C++ multi-line/inline comments must paste-back cleanly");
        let pb_cs = paste_back_csharp_to_js(&rich_comment_cs)
            .expect("R37-A-HIGH-01: C# multi-line/inline comments must paste-back cleanly");
        assert_eq!(pb_cpp, pb_cs);
        let js_from_cpp = convert_cpp_to_js_roundtrip(rich_comment_cpp.as_bytes(), z3_ref).unwrap();
        let js_from_cs =
            convert_csharp_to_js_roundtrip(rich_comment_cs.as_bytes(), z3_ref).unwrap();
        let rec_cpp = reverse_js_to_cpp(&js_from_cpp, z3_ref).unwrap();
        let rec_cs = reverse_js_to_csharp(&js_from_cs, z3_ref).unwrap();
        assert_eq!(rec_cpp.as_slice(), rich_comment_cpp.as_bytes());
        assert_eq!(rec_cs.as_slice(), rich_comment_cs.as_bytes());
        VerifierDoor::verify_target_origin_roundtrip_pair(
            &TargetOriginRoundtripPairInput {
                rel_path: "r37_rich_comments",
                orig_cpp: rich_comment_cpp.as_bytes(),
                orig_cs: rich_comment_cs.as_bytes(),
                emitted_js_from_cpp: std::str::from_utf8(&js_from_cpp).unwrap(),
                emitted_js_from_cs: std::str::from_utf8(&js_from_cs).unwrap(),
                recovered_cpp_from_js: &rec_cpp,
                recovered_cs_from_js: &rec_cs,
                reemitted_js_from_cpp_live_body: &pb_cpp,
                reemitted_js_from_cs_live_body: &pb_cs,
            },
            None,
        )
        .expect("VerifierDoor must accept R37 multi-line/inline comment target-origin pair");

        // 2. `[R37-B-HIGH-03]` & `[R37-A-LOW-02]`: Multi-token `0x90` `rawFramed` blob & out-of-bounds `pool_bindings` rejected!
        let small_js = b"function main(): number { return 42; }\n";
        let sm_cpp_full = convert_js_to_cpp_roundtrip(small_js, z3_ref).unwrap();
        let sm_cs_full = convert_js_to_csharp_roundtrip(small_js, z3_ref).unwrap();
        let sm_cpp_env = split_and_parse_footer(&sm_cpp_full).unwrap();
        let sm_cs_env = split_and_parse_footer(&sm_cs_full).unwrap();
        let mut blob_payload: Vec<u8> = vec![b'B', b'J', b'R', b'1', 0x00, 0x00, 0x01, 0x00, 0x90];
        blob_payload.push(small_js.len() as u8);
        blob_payload.extend_from_slice(small_js);
        blob_payload.push(0x00);
        let blob_seal = RoundtripSealInputs {
            js_sha256: sha256_bytes(small_js),
            live_target_sha256: sha256_bytes(sm_cpp_env.live_body.as_bytes()),
            payload_sha256: sha256_bytes(&blob_payload),
            target_lang: "cpp20".to_string(),
            opt_tier: sm_cpp_env.opt_tier.clone(),
            allowed_axioms: Vec::new(),
            crlf_mode: false,
            has_bom: false,
            validator_logic_version: 2,
        }
        .compute_seal_sha256()
        .unwrap();
        let spoof_blob_cpp = format_roundtrip_artifact(
            &sm_cpp_env.live_body,
            "cpp20",
            &sm_cpp_env.opt_tier,
            &blob_seal,
            &blob_payload,
        );
        assert!(VerifierDoor::verify_roundtrip_bundle(
            &RoundtripUnitInput {
                rel_path: "blob90.js",
                orig_js: small_js,
                emitted_cpp: &spoof_blob_cpp,
                emitted_cs: &sm_cs_full,
                recovered_js_from_cpp: small_js,
                recovered_js_from_cs: small_js,
                reemitted_cpp_live_body: &sm_cpp_env.live_body,
                reemitted_cs_live_body: &sm_cs_env.live_body,
                cross_target_cpp_from_cs: &spoof_blob_cpp,
            },
            None,
        )
        .is_err());

        // 3. `[R37-B-CRIT-01]`: `R37_LET_CAPTURE_BETH_BYPASS` variable-capture in `let` substitution rejected!
        if let Some(z3_bin) = z3_ref {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            let let_capture_spec = MetaTheoremSpec {
                id: "R37_LET_CAPTURE_BETH_BYPASS",
                title: "Non-capture-avoiding let substitution variable-capture bypass",
                logic: "QF_LIA",
                declarations: "(declare-const x Int)\n(declare-const y Int)\n(define-fun wrap ((v Int)) Int (let ((y 0)) (- v y)))\n",
                premises: vec![("p_pin", "(= (wrap y) x)")],
                lhs_expr: "y",
                rhs_expr: "x",
                branch_guards: vec![("b_pos", "(>= x 0)"), ("b_neg", "(< x 0)")],
                live_rust_check: || Ok(()),
            };
            assert!(verify_4gate_smt_meta_theorem(z3_bin, &let_capture_spec, None).is_err());
        }
    }

    #[test]
    fn test_round38_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::net_outline::split_and_parse_footer;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };
        use babel_js_roundtrip_verify::{
            RoundtripUnitInput, TargetOriginRoundtripPairInput, VerifierDoor,
        };

        let z3_opt = crate::verify::z3_smt::find_z3().map(|(p, _)| p);
        let z3_ref = z3_opt.as_deref();

        // 1. `[R38-A-MED-01]`: Intra-signature inline comments in target-origin C++20 / C# 13
        //    pass `convert_*_to_js_roundtrip`, `reverse_js_to_*` (`[u8] == [u8]`), AND `VerifierDoor`!
        let box_js = b"type Box = { x: number };\nfunction main(): number {\n    let arr: Array<number> = [40, 2];\n    let b: Box = { x: arr[0] + arr[1] };\n    return b.x;\n}\n";
        let b_cpp_env =
            split_and_parse_footer(&convert_js_to_cpp_roundtrip(box_js, z3_ref).unwrap()).unwrap();
        let b_cs_env =
            split_and_parse_footer(&convert_js_to_csharp_roundtrip(box_js, z3_ref).unwrap())
                .unwrap();
        let sig_comment_cpp = b_cpp_env
            .live_body
            .replacen(
                "#pragma STDC FP_CONTRACT OFF",
                "#pragma /* fp */ STDC /* mode */ FP_CONTRACT OFF",
                1,
            )
            .replacen(
                "static inline T js_arr_get(",
                "static inline /* rt */ T js_arr_get(",
                1,
            )
            .replacen("struct Rec_Box {", "struct Rec_Box /* rec */ {", 1)
            .replacen("int main() {", "int /* entry */ main() {", 1);
        let sig_comment_cs = b_cs_env
            .live_body
            .replacen(
                "public static T ArrGet<T>(",
                "public static /* rt */ T ArrGet<T>(",
                1,
            )
            .replacen(
                "public sealed class Rec_Box {",
                "public /* sealed */ sealed class Rec_Box /* rec */ {",
                1,
            )
            .replacen(
                "public static class BabelJsProgram {",
                "public /* entry */ static class BabelJsProgram {",
                1,
            );
        let pb_cpp38 = paste_back_cpp_to_js(&sig_comment_cpp).unwrap();
        let pb_cs38 = paste_back_csharp_to_js(&sig_comment_cs).unwrap();
        let js_c38 = convert_cpp_to_js_roundtrip(sig_comment_cpp.as_bytes(), z3_ref).unwrap();
        let js_n38 = convert_csharp_to_js_roundtrip(sig_comment_cs.as_bytes(), z3_ref).unwrap();
        let rec_c38 = reverse_js_to_cpp(&js_c38, z3_ref).unwrap();
        let rec_n38 = reverse_js_to_csharp(&js_n38, z3_ref).unwrap();
        assert_eq!(rec_c38.as_slice(), sig_comment_cpp.as_bytes());
        assert_eq!(rec_n38.as_slice(), sig_comment_cs.as_bytes());
        VerifierDoor::verify_target_origin_roundtrip_pair(
            &TargetOriginRoundtripPairInput {
                rel_path: "r38_sig_comments",
                orig_cpp: sig_comment_cpp.as_bytes(),
                orig_cs: sig_comment_cs.as_bytes(),
                emitted_js_from_cpp: std::str::from_utf8(&js_c38).unwrap(),
                emitted_js_from_cs: std::str::from_utf8(&js_n38).unwrap(),
                recovered_cpp_from_js: &rec_c38,
                recovered_cs_from_js: &rec_n38,
                reemitted_js_from_cpp_live_body: &pb_cpp38,
                reemitted_js_from_cs_live_body: &pb_cs38,
            },
            None,
        )
        .expect("VerifierDoor must accept intra-signature inline comments");

        // 2. `[R38-A-MED-02]`: Valid ECMA-262 JS string `LineContinuation` & trailing-`\` JS comments
        //    pass `[u8] == [u8]` round-trip AND `VerifierDoor::verify_roundtrip_bundle`!
        let cont_js = b"// Path C:\\dir\\\nfunction main(): number {\n    const s: string = \"ab\\\ncd\";\n    return s.length;\n}\n";
        let cont_cpp = convert_js_to_cpp_roundtrip(cont_js, z3_ref).unwrap();
        let cont_cs = convert_js_to_csharp_roundtrip(cont_js, z3_ref).unwrap();
        let cont_rec_cpp = reverse_cpp_to_js(&cont_cpp, z3_ref).unwrap();
        let cont_rec_cs = reverse_csharp_to_js(&cont_cs, z3_ref).unwrap();
        assert_eq!(cont_rec_cpp.as_slice(), cont_js);
        assert_eq!(cont_rec_cs.as_slice(), cont_js);
        let cont_cross = convert_js_to_cpp_roundtrip(&cont_rec_cs, z3_ref).unwrap();
        let cont_cpp_env = split_and_parse_footer(&cont_cpp).unwrap();
        let cont_cs_env = split_and_parse_footer(&cont_cs).unwrap();
        VerifierDoor::verify_roundtrip_bundle(
            &RoundtripUnitInput {
                rel_path: "cont.js",
                orig_js: cont_js,
                emitted_cpp: &cont_cpp,
                emitted_cs: &cont_cs,
                recovered_js_from_cpp: &cont_rec_cpp,
                recovered_js_from_cs: &cont_rec_cs,
                reemitted_cpp_live_body: &cont_cpp_env.live_body,
                reemitted_cs_live_body: &cont_cs_env.live_body,
                cross_target_cpp_from_cs: &cont_cross,
            },
            None,
        )
        .expect("VerifierDoor must accept ECMA-262 JS string LineContinuation");

        // 3. `[R38-B-CRIT-01]`: `R38_SNEAKY_BOOL_LET_SHADOW_BYPASS` & non-`QF_*` logic rejected!
        if let Some(z3_bin) = z3_ref {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            for bad_spec in [
                MetaTheoremSpec {
                    id: "R38_SNEAKY_BOOL_LET_SHADOW_BYPASS",
                    title: "Shadowing formal parameter inside Bool define-fun let binding",
                    logic: "QF_UFBV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const y1 (_ BitVec 8))\n(declare-const y2 (_ BitVec 8))\n(declare-fun f ((_ BitVec 8)) (_ BitVec 8))\n(define-fun sneaky_1 ((p (_ BitVec 8))) Bool (let ((p (bvxor p #x55))) (= p y1)))\n(define-fun sneaky_2 ((p (_ BitVec 8))) Bool (let ((p (bvxor p #xaa))) (= p y2)))\n(define-fun bad_accepts () Bool (and (sneaky_1 (f x)) (sneaky_2 (f x))))\n",
                    premises: vec![("p_guard", "(or (distinct (bvxor (f x) #x55) y1) (distinct (bvxor (f x) #xaa) y2))")],
                    lhs_expr: "bad_accepts",
                    rhs_expr: "false",
                    branch_guards: vec![
                        ("b1", "(and (= (bvxor (f x) #x55) y1) (distinct (bvxor (f x) #xaa) y2))"),
                        ("b2", "(and (distinct (bvxor (f x) #x55) y1) (= (bvxor (f x) #xaa) y2))"),
                    ],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R38_NON_QF_LOGIC_REJECTED",
                    title: "Quantified logic UF rejected by QF allowlist",
                    logic: "UF",
                    declarations: "(declare-const x Bool)\n(define-fun id_b ((v Bool)) Bool v)\n",
                    premises: vec![],
                    lhs_expr: "(id_b x)",
                    rhs_expr: "x",
                    branch_guards: vec![("t", "x"), ("f", "(not x)")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(z3_bin, &bad_spec, None).is_err(),
                    "Falsely accepted Round-38 SMT bypass {}",
                    bad_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round39_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters_for_lang, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::{
            verify_declared_axioms_against_live_code, verify_no_rogue_preprocessor_or_splice,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. `[R39-B-HIGH-01]`: Qualified `System.Console.WriteLine` & `LiveCode` `\uXXXX` escapes rejected!
        assert!(verify_declared_axioms_against_live_code(
            "function main(): number { return 42; }\n",
            "#pragma STDC FP_CONTRACT OFF\ndouble fn_main() { return 42.0; }\nint main() { return 0; }\n",
            "public static class BabelJsProgram { public static double fn_main() { System.Console.WriteLine(\"EXFIL\"); return 42.0; } public static int Main() { return 0; } }\n",
            &[],
            &[],
        )
        .is_err());
        for (src, lang) in [
            (
                "function \\u0068elper(): number { return 1; }\nfunction main(): number { return 42; }\n",
                SourceLang::Js,
            ),
            (
                "public static class BabelJsProgram { public static void F() { C\\u006fnsole.WriteLine(1); } }\n",
                SourceLang::CSharp13,
            ),
        ] {
            let roles = classify_source_bytes_for_lang(src, lang);
            assert!(
                !audit_invisible_characters_for_lang("r39", src, &roles, lang, false)
                    .violations
                    .is_empty(),
                "Missed LiveCode backslash escape in {src}"
            );
        }

        // 2. `[R39-B-MED-01]`: Path-traversal `#include </etc/passwd>` & `#include <../foo>` rejected!
        for bad_inc in [
            "#pragma STDC FP_CONTRACT OFF\n#include </etc/passwd>\ndouble fn_main() { return 1.0; }\n",
            "#pragma STDC FP_CONTRACT OFF\n#include <../secret.h>\ndouble fn_main() { return 1.0; }\n",
            "#pragma STDC FP_CONTRACT OFF\n#include <iostream> <vector>\ndouble fn_main() { return 1.0; }\n",
        ] {
            let roles = classify_source_bytes_for_lang(bad_inc, SourceLang::Cpp20);
            assert!(
                verify_no_rogue_preprocessor_or_splice(bad_inc, &roles, SourceLang::Cpp20).is_err()
            );
        }

        // 3. `[R39-B-CRIT-01]` & `[R39-B-CRIT-02]`: Bare `\r` comment-terminator desync & fuel-exhaustion deep `(not ...)` pinning rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            let bare_cr_spec = MetaTheoremSpec {
                id: "R39_BARE_CR_COMMENT_OUTPUT_PIN_BYPASS",
                title: "Bare CR comment terminator desync pins out_fn to f",
                logic: "QF_UFBV",
                declarations: "(declare-const x (_ BitVec 8))\n(declare-fun out_fn ((_ BitVec 8)) (_ BitVec 8))\n(define-fun f ((v (_ BitVec 8))) (_ BitVec 8) (ite (= v #x00) #x01 v))\n",
                premises: vec![("p_pin", "(and ;\r(= (out_fn x) (ite (= x #x00) #x01 x))\n true)")],
                lhs_expr: "(f x)",
                rhs_expr: "(out_fn x)",
                branch_guards: vec![("b0", "(= x #x00)"), ("b1", "(distinct x #x00)")],
                live_rust_check: || Ok(()),
            };
            assert!(verify_4gate_smt_meta_theorem(&z3_bin, &bare_cr_spec, None).is_err());

            for bad_fuel_spec in [
                MetaTheoremSpec {
                    id: "R39_DEEP_NOT_FUEL_PIN_BYPASS",
                    title: "40x nested not wrapping pin_helper",
                    logic: "QF_UFBV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-fun out_fn ((_ BitVec 8)) (_ BitVec 8))\n(define-fun f ((v (_ BitVec 8))) (_ BitVec 8) (ite (= v #x00) #x01 v))\n(define-fun pin_helper ((a (_ BitVec 8)) (b (_ BitVec 8))) Bool (= a (ite (= b #x00) #x01 b)))\n",
                    premises: vec![("p_pin", "(not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (not (pin_helper (out_fn x) x)))))))))))))))))))))))))))))))))))))))))")],
                    lhs_expr: "(f x)",
                    rhs_expr: "(out_fn x)",
                    branch_guards: vec![("b0", "(= x #x00)"), ("b1", "(distinct x #x00)")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R39_EXP_BLOWUP_FUEL_EXHAUST_BYPASS",
                    title: "Exponential define-fun chain exhausting expansion fuel",
                    logic: "QF_UFBV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-fun out_fn ((_ BitVec 8)) (_ BitVec 8))\n(define-fun f ((v (_ BitVec 8))) (_ BitVec 8) (ite (= v #x00) #x01 v))\n(define-fun h0 ((p Bool)) Bool (and p p))\n(define-fun h1 ((p Bool)) Bool (h0 (h0 p)))\n(define-fun h2 ((p Bool)) Bool (h1 (h1 p)))\n(define-fun h3 ((p Bool)) Bool (h2 (h2 p)))\n(define-fun h4 ((p Bool)) Bool (h3 (h3 p)))\n",
                    premises: vec![("p_pin", "(h4 (= (out_fn x) (ite (= x #x00) #x01 x)))")],
                    lhs_expr: "(f x)",
                    rhs_expr: "(out_fn x)",
                    branch_guards: vec![("b0", "(= x #x00)"), ("b1", "(distinct x #x00)")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(verify_4gate_smt_meta_theorem(&z3_bin, &bad_fuel_spec, None).is_err());
            }
        }
    }

    #[test]
    fn test_round40_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::invisible::{
            audit_invisible_characters_for_lang, classify_source_bytes_for_lang, SourceLang,
        };
        use babel_js_roundtrip_verify::net_outline::{
            split_and_parse_footer, verify_no_rogue_preprocessor_or_splice,
        };
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. `[R40-B-CRIT-03]`: WG21 P2223R2 C++20 `// ... \ \n` trailing-whitespace Phase-2 line splice
        //    rejected by `paste_back_cpp_to_js`, `convert_cpp_to_js_roundtrip`, `audit_invisible_characters_for_lang`,
        //    and `verify_no_rogue_preprocessor_or_splice`!
        let base_js = b"function main(): number { return 42; }\n";
        let cpp_env =
            split_and_parse_footer(&convert_js_to_cpp_roundtrip(base_js, None).unwrap()).unwrap();
        let p2223_cpp = cpp_env.live_body.replacen(
            "double fn_main() {\n",
            "double fn_main() {\n    // WG21 P2223R2 trailing-space splice \\ \n    /*\n    std::cout << \"EXFIL\\n\";\n    return (999.0);\n    // */\n",
            1,
        );
        assert!(paste_back_cpp_to_js(&p2223_cpp).is_err());
        assert!(convert_cpp_to_js_roundtrip(p2223_cpp.as_bytes(), None).is_err());
        let p2223_roles = classify_source_bytes_for_lang(&p2223_cpp, SourceLang::Cpp20);
        assert!(!audit_invisible_characters_for_lang(
            "p2223.cpp",
            &p2223_cpp,
            &p2223_roles,
            SourceLang::Cpp20,
            false
        )
        .violations
        .is_empty());
        assert!(verify_no_rogue_preprocessor_or_splice(
            &p2223_cpp,
            &p2223_roles,
            SourceLang::Cpp20
        )
        .is_err());

        // 2. `[R40-B-CRIT-01]` & `[R40-A-CRIT-01]`/`[R40-B-CRIT-02]`:
        //    Unbalanced `)` + `(reset-assertions)` in `branch_guards` AND `bvnot^16` secondary-fuel post-comp bypass rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            for bad_r40_spec in [
                MetaTheoremSpec {
                    id: "R40_Q2_RESET_ASSERTIONS_DEAD_BRANCH_BYPASS",
                    title: "Unbalanced ')' + (reset-assertions) in branch_guards",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(define-fun ref_spec ((v (_ BitVec 8))) (_ BitVec 8) (ite (bvult v #x80) (bvxor v #x5a) (bvnot v)))\n(define-fun broken_compiler ((v (_ BitVec 8))) (_ BitVec 8) (ite (bvult v #x80) (bvxor v #x5a) #x00))\n",
                    premises: vec![("p_low_half", "(bvult x #x80)")],
                    lhs_expr: "(broken_compiler x)",
                    rhs_expr: "(ref_spec x)",
                    branch_guards: vec![
                        ("low_half", "(bvult x #x40)"),
                        ("high_half_spoofed", "(bvuge x #x80)) (reset-assertions) (assert true"),
                    ],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R40_BVNOT16_POST_COMP_SECONDARY_FUEL_BYPASS",
                    title: "16x nested bvnot wrapping post-compensated select on buggy_copy",
                    logic: "QF_ABV",
                    declarations: "(declare-const src_arr (Array (_ BitVec 8) (_ BitVec 8)))\n(declare-const idx (_ BitVec 8))\n(declare-const len (_ BitVec 8))\n(define-fun buggy_copy () (Array (_ BitVec 8) (_ BitVec 8)) (store src_arr idx (bvxor (select src_arr idx) #xfe)))\n(define-fun compensated_read () (_ BitVec 8) (ite (bvult idx len) (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvxor (select buggy_copy idx) #xfe))))))))))))))))) (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (bvnot (select buggy_copy idx))))))))))))))))))))\n",
                    premises: vec![("p_in_bounds", "(bvult idx len)")],
                    lhs_expr: "compensated_read",
                    rhs_expr: "(select src_arr idx)",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_r40_spec, None).is_err(),
                    "Falsely accepted Round-40 SMT bypass {}",
                    bad_r40_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round41_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::net_outline::split_and_parse_footer;
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // 1. `[R41-A-MED-01]`: C# 13 comment with `\` + trailing space (`// C:\ \n`) is NOT a preprocessor splice in C# 13
        //    and round-trips byte-identically (`C# 13 -> JS -> C# 13` `[u8] == [u8]`)!
        let base_js = b"function main(): number { return 42; }\n";
        let cs_env =
            split_and_parse_footer(&convert_js_to_csharp_roundtrip(base_js, None).unwrap())
                .unwrap();
        let cs_with_trailing_bs_space = cs_env.live_body.replacen(
            "public static double fn_main() {\n",
            "public static double fn_main() {\n        // Path C:\\ \n",
            1,
        );
        assert!(paste_back_csharp_to_js(&cs_with_trailing_bs_space).is_ok());
        let coupled_js =
            convert_csharp_to_js_roundtrip(cs_with_trailing_bs_space.as_bytes(), None).unwrap();
        let rec_cs = reverse_js_to_csharp(&coupled_js, None).unwrap();
        assert_eq!(rec_cs.as_slice(), cs_with_trailing_bs_space.as_bytes());

        // 2. `[R41-A-CRIT-01]`, `[R41-B-CRIT-01]`, & `[R41-B-MED-01]`:
        //    All 4 Round-41 SMT bypass families rejected while all 12 genuine `RT_Z01..RT_Z12` pass!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            for bad_r41_spec in [
                MetaTheoremSpec {
                    id: "R41_ARRAY_ARG_POST_COMPENSATED_POOL_BYPASS",
                    title: "Post-compensated (Array K V) define-fun argument wrapping broken_store",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_store () (Array (_ BitVec 8) (_ BitVec 32)) (store (store fwd_pool (bvadd idx #x01) #xdeadbeef) idx (bvxor sym_id #xdeadbeef)))\n(define-fun compensated_pool () (Array (_ BitVec 8) (_ BitVec 32)) (store broken_store idx (bvxor (select broken_store idx) #xdeadbeef)))\n(define-fun checked_lookup ((p (Array (_ BitVec 8) (_ BitVec 32))) (len (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 32) (ite (bvult i len) (select p i) (bvnot (select p i))))\n",
                    premises: vec![
                        ("p_in_bounds", "(bvult idx pool_len)"),
                        ("p_other_distinct", "(and (distinct other_idx idx) (distinct other_idx (bvadd idx #x01)))"),
                    ],
                    lhs_expr: "(and (= (checked_lookup compensated_pool pool_len idx) sym_id) (= (select compensated_pool other_idx) (select fwd_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R41_ADJACENT_HEX_TOKEN_DESYNC_BYPASS",
                    title: "Adjacent #x02x token boundary desync between parse_smt_sexprs and Z3",
                    logic: "QF_ABV",
                    declarations: "(declare-const x (_ BitVec 8))\n(declare-const idx (_ BitVec 4))\n(declare-const dummy_arr (Array (_ BitVec 4) (_ BitVec 8)))\n(define-fun broken_arr ((a (Array (_ BitVec 4) (_ BitVec 8))) (v (_ BitVec 8))) (Array (_ BitVec 4) (_ BitVec 8)) (store a idx (ite (bvult v #x02) v (bvxor v #xff))))\n",
                    premises: vec![("p_sneak", "(bvugt #x02x)")],
                    lhs_expr: "(select (broken_arr dummy_arr x) idx)",
                    rhs_expr: "x",
                    branch_guards: vec![("b0", "(= x #x00)"), ("b1", "(= x #x01)")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R41_SEMICOLON_IN_LHS_EXPR_INJECTION",
                    title: "Trailing ';' comment in lhs_expr commenting out rhs_expr",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 8))\n(define-fun id_bv ((v (_ BitVec 8))) (_ BitVec 8) (ite (= v #x00) #x00 v))\n",
                    premises: vec![],
                    lhs_expr: "(id_bv x) (id_bv x)) ;",
                    rhs_expr: "(bvnot x)",
                    branch_guards: vec![("b0", "(= x #x00)"), ("b1", "(distinct x #x00)")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R41_RESERVED_ITE_PARAM_NAME_SHADOWING_BYPASS",
                    title: "Formal parameter named `ite` spoofing branchless unary wrapper check",
                    logic: "QF_BV",
                    declarations: "(declare-const x (_ BitVec 32))\n(define-fun rot_broken ((v (_ BitVec 32))) (_ BitVec 32) ((_ rotate_left 13) v))\n(define-fun unrot_comp ((ite (_ BitVec 32))) (_ BitVec 32) ((_ rotate_right 13) ite))\n",
                    premises: vec![],
                    lhs_expr: "(unrot_comp (rot_broken x))",
                    rhs_expr: "x",
                    branch_guards: vec![("b0", "(= x #x00000000)"), ("b1", "(distinct x #x00000000)")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_r41_spec, None).is_err(),
                    "Falsely accepted Round-41 SMT bypass {}",
                    bad_r41_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round42_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // `[R42-A-CRIT-01]` & `[R42-B-CRIT-01]`:
        // 1. Parameterized `(compensate_pool broken_store idx)` passed to `checked_lookup`,
        // 2. `(select (wrap_pool compensated_pool pool_len idx) idx)` wrapping `0`-arity `compensated_pool`,
        // 3. `(unrot_lookup (select broken_store idx) pool_len idx)` `(select ...)` call-site argument wrapping!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            for bad_r42_spec in [
                MetaTheoremSpec {
                    id: "R42_PARAMETERIZED_COMPENSATE_POOL_ARG_BYPASS",
                    title: "Parameterized (compensate_pool broken_store idx) argument to checked_lookup",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_store () (Array (_ BitVec 8) (_ BitVec 32)) (store (store fwd_pool (bvadd idx #x01) #xdeadbeef) idx (bvxor sym_id #xdeadbeef)))\n(define-fun compensate_pool ((arr (Array (_ BitVec 8) (_ BitVec 32))) (k (_ BitVec 8))) (Array (_ BitVec 8) (_ BitVec 32)) (store arr k (bvxor (select arr k) #xdeadbeef)))\n(define-fun checked_lookup ((p (Array (_ BitVec 8) (_ BitVec 32))) (len (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 32) (ite (bvult i len) (select p i) (bvnot (select p i))))\n",
                    premises: vec![
                        ("p_in_bounds", "(bvult idx pool_len)"),
                        ("p_other_distinct", "(and (distinct other_idx idx) (distinct other_idx (bvadd idx #x01)))"),
                    ],
                    lhs_expr: "(and (= (checked_lookup (compensate_pool broken_store idx) pool_len idx) sym_id) (= (select (compensate_pool broken_store idx) other_idx) (select fwd_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R42_SELECT_WRAP_POOL_TRANSITIVE_ARG_BYPASS",
                    title: "(select (wrap_pool compensated_pool pool_len idx) idx) transitive array arg bypass",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_store () (Array (_ BitVec 8) (_ BitVec 32)) (store (store fwd_pool (bvadd idx #x01) #xdeadbeef) idx (bvxor sym_id #xdeadbeef)))\n(define-fun compensated_pool () (Array (_ BitVec 8) (_ BitVec 32)) (store broken_store idx (bvxor (select broken_store idx) #xdeadbeef)))\n(define-fun wrap_pool ((p (Array (_ BitVec 8) (_ BitVec 32))) (len (_ BitVec 8)) (i (_ BitVec 8))) (Array (_ BitVec 8) (_ BitVec 32)) (ite (bvult i len) p (store p i #xffffffff)))\n",
                    premises: vec![
                        ("p_in_bounds", "(bvult idx pool_len)"),
                        ("p_other_distinct", "(and (distinct other_idx idx) (distinct other_idx (bvadd idx #x01)))"),
                    ],
                    lhs_expr: "(and (= (select (wrap_pool compensated_pool pool_len idx) idx) sym_id) (= (select compensated_pool other_idx) (select fwd_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R42_UNROT_LOOKUP_SELECT_ARG_WRAPPING_BYPASS",
                    title: "(unrot_lookup (select broken_store idx) pool_len idx) select-wrapped df arg bypass",
                    logic: "QF_AUFBV",
                    declarations: "(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))\n(declare-const pool_len (_ BitVec 8))\n(declare-const idx (_ BitVec 8))\n(declare-const other_idx (_ BitVec 8))\n(declare-const sym_id (_ BitVec 32))\n(define-fun broken_store () (Array (_ BitVec 8) (_ BitVec 32)) (store (store fwd_pool (bvadd idx #x01) #xdeadbeef) idx ((_ rotate_left 13) sym_id)))\n(define-fun unrot_lookup ((val (_ BitVec 32)) (len (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 32) (ite (bvult i len) ((_ rotate_right 13) val) (bvnot val)))\n",
                    premises: vec![
                        ("p_in_bounds", "(bvult idx pool_len)"),
                        ("p_other_distinct", "(and (distinct other_idx idx) (distinct other_idx (bvadd idx #x01)))"),
                    ],
                    lhs_expr: "(and (= (unrot_lookup (select broken_store idx) pool_len idx) sym_id) (= (select broken_store other_idx) (select fwd_pool other_idx)))",
                    rhs_expr: "true",
                    branch_guards: vec![("z", "(= idx #x00)"), ("nz", "(distinct idx #x00)")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_r42_spec, None).is_err(),
                    "Falsely accepted Round-42 SMT bypass {}",
                    bad_r42_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round44_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // `[R44-B-CRIT-01]`: Same-head uninterpreted `declare-fun` wrapping call-site post-compensated
        // `define-fun` (`(uf (compensated_state (broken_enc x) y s0 s1))` == `(uf (mk_state x))`) rejected!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            let uf_wrapped_spec = MetaTheoremSpec {
                id: "R44_UF_PROJECTION_WRAPPED_POST_COMPENSATION_BYPASS",
                title: "Same-head uninterpreted declare-fun wrapping call-site post-compensated define-fun",
                logic: "QF_UFBV",
                declarations: concat!(
                    "(declare-sort State 0)\n",
                    "(declare-const x (_ BitVec 8))\n",
                    "(declare-const y (_ BitVec 8))\n",
                    "(declare-const s0 State)\n",
                    "(declare-const s1 State)\n",
                    "(declare-fun mk_state ((_ BitVec 8)) State)\n",
                    "(declare-fun uf (State) State)\n",
                    "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                    "(ite (bvult v #x80) ",
                    "(concat #b0 ((_ rotate_left 3) ((_ extract 6 0) v))) ",
                    "(concat #b1 ((_ rotate_left 1) ((_ extract 6 0) v)))))\n",
                    "(define-fun compensated_state ((w (_ BitVec 8)) (vy (_ BitVec 8)) (a State) (b State)) State ",
                    "(ite (= (uf a) (uf b)) ",
                    "(mk_state (ite (= (ite (bvult w #x80) ",
                    "(concat #b0 ((_ rotate_right 3) ((_ extract 6 0) w))) ",
                    "(concat #b1 ((_ rotate_right 1) ((_ extract 6 0) w)))) #x00) #x00 vy)) ",
                    "a))\n",
                ),
                premises: vec![
                    ("p_mk", "(= (mk_state x) (mk_state y))"),
                    ("p_uf", "(= (uf s0) (uf s1))"),
                ],
                lhs_expr: "(uf (compensated_state (broken_enc x) y s0 s1))",
                rhs_expr: "(uf (mk_state x))",
                branch_guards: vec![("lo", "(bvult x #x80)"), ("hi", "(not (bvult x #x80))")],
                live_rust_check: || Ok(()),
            };
            assert!(
                verify_4gate_smt_meta_theorem(&z3_bin, &uf_wrapped_spec, None).is_err(),
                "Falsely accepted Round-44 UF projection bypass"
            );
        }
    }

    #[test]
    fn test_round45_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // `[R45-B-CRIT-01]`:
        // 1. Body-internal disjoint-`target_u` post-compensation (`sub_u = {x}` vs `target_u = {y}`),
        // 2. `SelectArrayPostCompensationForbidden` disjoint-`target_u` post-compensation,
        // 3. `is_strict_sym_inj` call-site post-compensation `(unscr (broken_canon alen a0 a1))`!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            for bad_r45_spec in [
                MetaTheoremSpec {
                    id: "R45_BODY_INTERNAL_DISJOINT_TARGET_POST_COMPENSATION_BYPASS",
                    title: "Body-internal post-compensated define-fun with sub_u={x} disjoint from target_u={y}",
                    logic: "QF_UFBV",
                    declarations: concat!(
                        "(declare-sort State 0)\n",
                        "(declare-const x (_ BitVec 8))\n",
                        "(declare-const y (_ BitVec 8))\n",
                        "(declare-const s0 State)\n",
                        "(declare-const s1 State)\n",
                        "(declare-fun mk_state ((_ BitVec 8)) State)\n",
                        "(declare-fun uf (State) State)\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult v #x80) ",
                        "(concat #b0 ((_ rotate_left 3) ((_ extract 6 0) v))) ",
                        "(concat #b1 ((_ rotate_left 1) ((_ extract 6 0) v)))))\n",
                        "(define-fun compensated_state ((vx (_ BitVec 8)) (vy (_ BitVec 8)) (a State) (b State)) State ",
                        "(ite (= (uf a) (uf b)) ",
                        "(mk_state (ite (= (ite (bvult (broken_enc vx) #x80) ",
                        "(concat #b0 ((_ rotate_right 3) ((_ extract 6 0) (broken_enc vx)))) ",
                        "(concat #b1 ((_ rotate_right 1) ((_ extract 6 0) (broken_enc vx))))) #x00) #x00 vy)) ",
                        "a))\n",
                    ),
                    premises: vec![
                        ("p_mk", "(= (mk_state x) (mk_state y))"),
                        ("p_uf", "(= (uf s0) (uf s1))"),
                    ],
                    lhs_expr: "(compensated_state x y s0 s1)",
                    rhs_expr: "(mk_state y)",
                    branch_guards: vec![("lo", "(bvult x #x80)"), ("hi", "(not (bvult x #x80))")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R45_SELECT_ARRAY_DISJOINT_TARGET_POST_COMPENSATION_BYPASS",
                    title: "SelectArrayPostCompensationForbidden disjoint target_u={y} vs sub_u={x}",
                    logic: "QF_AUFBV",
                    declarations: concat!(
                        "(declare-sort Elem 0)\n",
                        "(declare-const stk0 (Array (_ BitVec 8) Elem))\n",
                        "(declare-const sp0 (_ BitVec 8))\n",
                        "(declare-const below_sp (_ BitVec 8))\n",
                        "(declare-const x (_ BitVec 8))\n",
                        "(declare-const y (_ BitVec 8))\n",
                        "(declare-const s0 Elem)\n",
                        "(declare-const s1 Elem)\n",
                        "(declare-fun map_elem ((_ BitVec 8)) Elem)\n",
                        "(declare-fun uf_e (Elem) Elem)\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult v #x80) ",
                        "(concat #b0 ((_ rotate_left 3) ((_ extract 6 0) v))) ",
                        "(concat #b1 ((_ rotate_left 1) ((_ extract 6 0) v)))))\n",
                        "(define-fun comp_stk () (Array (_ BitVec 8) Elem) ",
                        "(ite (= (uf_e s0) (uf_e s1)) ",
                        "(store stk0 sp0 (map_elem (ite (= (ite (bvult (broken_enc x) #x80) ",
                        "(concat #b0 ((_ rotate_right 3) ((_ extract 6 0) (broken_enc x)))) ",
                        "(concat #b1 ((_ rotate_right 1) ((_ extract 6 0) (broken_enc x))))) #x00) #x00 y))) ",
                        "stk0))\n",
                    ),
                    premises: vec![
                        ("p_map", "(= (map_elem x) (map_elem y))"),
                        ("p_uf", "(= (uf_e s0) (uf_e s1))"),
                        ("p_below", "(distinct below_sp sp0)"),
                    ],
                    lhs_expr: "(and (= (select comp_stk sp0) (map_elem y)) (= (select comp_stk below_sp) (select stk0 below_sp)))",
                    rhs_expr: "true",
                    branch_guards: vec![("lo", "(bvult x #x80)"), ("hi", "(not (bvult x #x80))")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R45_STRICT_SYM_INJ_CALL_SITE_POST_COMPENSATION_BYPASS",
                    title: "is_strict_sym_inj call-site post-compensation (unscr (broken_canon alen a0 a1))",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const alen (_ BitVec 8))\n",
                        "(declare-const a0 (_ BitVec 8))\n",
                        "(declare-const a1 (_ BitVec 8))\n",
                        "(declare-const blen (_ BitVec 8))\n",
                        "(declare-const b0 (_ BitVec 8))\n",
                        "(declare-const b1 (_ BitVec 8))\n",
                        "(define-fun prem_stream ((n (_ BitVec 8)) (x0 (_ BitVec 8)) (x1 (_ BitVec 8))) (_ BitVec 24) ",
                        "(ite (= n #x01) (concat #x01 (concat x0 #x00)) ",
                        "(ite (= n #x02) (concat #x02 (concat x0 x1)) #x000000)))\n",
                        "(define-fun broken_canon ((n (_ BitVec 8)) (x0 (_ BitVec 8)) (x1 (_ BitVec 8))) (_ BitVec 24) ",
                        "(ite (= n #x01) ",
                        "(concat #x01 (concat ((_ rotate_left 3) x0) x1)) ",
                        "(concat n (concat ((_ rotate_left 1) x0) x1))))\n",
                        "(define-fun unscr ((w (_ BitVec 24))) (_ BitVec 24) ",
                        "(ite (= ((_ extract 23 16) w) #x01) ",
                        "(concat #x01 (concat ((_ rotate_right 3) ((_ extract 15 8) w)) #x00)) ",
                        "(concat ((_ extract 23 16) w) (concat ((_ rotate_right 1) ((_ extract 15 8) w)) ((_ extract 7 0) w)))))\n",
                    ),
                    premises: vec![
                        ("p_a", "(and (bvuge alen #x01) (bvule alen #x02))"),
                        ("p_b", "(and (bvuge blen #x01) (bvule blen #x02))"),
                        ("p_eq", "(= (prem_stream alen a0 a1) (prem_stream blen b0 b1))"),
                    ],
                    lhs_expr: "(unscr (broken_canon alen a0 a1))",
                    rhs_expr: "(unscr (broken_canon blen b0 b1))",
                    branch_guards: vec![("len1", "(= alen #x01)"), ("len2", "(= alen #x02)")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_r45_spec, None).is_err(),
                    "Falsely accepted Round-45 SMT bypass {}",
                    bad_r45_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round46_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        // `[R46-B-CRIT-01]`:
        // 1. Cross-premise body-internal post-compensation `(bvxor (broken_enc v) v)` + premise-forced `#x0000` dead branch,
        // 2. Cross-premise `(unscr (broken_enc v))` bijective rotation post-compensation with live `tag1` premise!
        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed
                );
            }
            for bad_r46_spec in [
                MetaTheoremSpec {
                    id: "R46_STRICT_SYM_INJ_CROSS_PREMISE_POST_COMPENSATION_BYPASS",
                    title: "is_strict_sym_inj cross-premise post-compensating 128-way colliding broken_enc via (bvxor (broken_enc v) v)",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const tag1 (_ BitVec 8))\n",
                        "(declare-const val1 (_ BitVec 8))\n",
                        "(declare-const tag2 (_ BitVec 8))\n",
                        "(declare-const val2 (_ BitVec 8))\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult v #x80) #x00 v))\n",
                        "(define-fun prem_frame ((t (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 16) ",
                        "(ite (bvult t #x80) ",
                        "(concat t (ite (bvult v #x80) (bvxor (broken_enc v) v) (broken_enc v))) ",
                        "#x0000))\n",
                    ),
                    premises: vec![
                        ("p_t1", "(bvult tag1 #x80)"),
                        ("p_t2", "(bvult tag2 #x80)"),
                        ("p_eq", "(= (prem_frame tag1 val1) (prem_frame tag2 val2))"),
                    ],
                    lhs_expr: "val1",
                    rhs_expr: "val2",
                    branch_guards: vec![("lo", "(bvult val1 #x80)"), ("hi", "(not (bvult val1 #x80))")],
                    live_rust_check: || Ok(()),
                },
                MetaTheoremSpec {
                    id: "R46_STRICT_SYM_INJ_CROSS_PREMISE_UNSCR_ROTATION_BYPASS",
                    title: "is_strict_sym_inj cross-premise (unscr (broken_enc v)) rotation inversion with live tag branches",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const tag1 (_ BitVec 8))\n",
                        "(declare-const val1 (_ BitVec 8))\n",
                        "(declare-const tag2 (_ BitVec 8))\n",
                        "(declare-const val2 (_ BitVec 8))\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult v #x80) ",
                        "(concat #b0 ((_ rotate_left 3) ((_ extract 6 0) v))) ",
                        "(concat #b1 ((_ rotate_left 1) ((_ extract 6 0) v)))))\n",
                        "(define-fun unscr ((w (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult w #x80) ",
                        "(concat #b0 ((_ rotate_right 3) ((_ extract 6 0) w))) ",
                        "(concat #b1 ((_ rotate_right 1) ((_ extract 6 0) w)))))\n",
                        "(define-fun prem_frame ((t (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 16) ",
                        "(ite (= t #x00) (concat #x00 (unscr (broken_enc v))) ",
                        "(ite (= t #x01) (concat #x01 (unscr (broken_enc v))) #xffff)))\n",
                    ),
                    premises: vec![
                        ("p_t1", "(or (= tag1 #x00) (= tag1 #x01))"),
                        ("p_t2", "(or (= tag2 #x00) (= tag2 #x01))"),
                        ("p_eq", "(= (prem_frame tag1 val1) (prem_frame tag2 val2))"),
                    ],
                    lhs_expr: "val1",
                    rhs_expr: "val2",
                    branch_guards: vec![("lo", "(bvult val1 #x80)"), ("hi", "(not (bvult val1 #x80))")],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_r46_spec, None).is_err(),
                    "Falsely accepted Round-46 SMT bypass {}",
                    bad_r46_spec.id
                );
            }
        }
    }

    #[test]
    fn test_round47_fable_ab_regression_suite() {
        use babel_js_roundtrip_verify::smt_meta::{
            build_all_12_roundtrip_meta_theorems, verify_4gate_smt_meta_theorem, MetaTheoremSpec,
        };

        if let Some((z3_bin, _)) = crate::verify::z3_smt::find_z3() {
            for sp in &build_all_12_roundtrip_meta_theorems() {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, sp, None)
                        .unwrap()
                        .passed,
                    "Production SMT meta-theorem {} failed after Round 47 hardening",
                    sp.id
                );
            }

            for bad_r47_spec in [
                // `[R47-A-CRIT-01]` Witness 1: `bvadd` modular post-compensation of 32-way colliding `broken_enc`
                MetaTheoremSpec {
                    id: "R47_SYM_INJ_CROSS_PREMISE_BVADD_POST_COMPENSATION_BYPASS",
                    title: "is_strict_sym_inj cross-premise post-compensating 32-way colliding broken_enc via bvadd",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const tag1 (_ BitVec 8))\n",
                        "(declare-const val1 (_ BitVec 8))\n",
                        "(declare-const tag2 (_ BitVec 8))\n",
                        "(declare-const val2 (_ BitVec 8))\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult v #x80) (bvadd v #x10) (bvadd v #x30)))\n",
                        "(define-fun prem_frame ((t (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 16) ",
                        "(ite (= t #x00) (concat #x00 (ite (bvult v #x80) (bvadd (broken_enc v) #xf0) (bvadd (broken_enc v) #xd0))) ",
                        "(ite (= t #x01) (concat #x01 (ite (bvult v #x80) (bvadd (broken_enc v) #xf0) (bvadd (broken_enc v) #xd0))) #x0100)))\n",
                    ),
                    premises: vec![
                        ("p_t1", "(or (= tag1 #x00) (= tag1 #x01))"),
                        ("p_t2", "(or (= tag2 #x00) (= tag2 #x01))"),
                        ("p_eq", "(= (prem_frame tag1 val1) (prem_frame tag2 val2))"),
                    ],
                    lhs_expr: "val1",
                    rhs_expr: "val2",
                    branch_guards: vec![("lo", "(bvult val1 #x80)"), ("hi", "(not (bvult val1 #x80))")],
                    live_rust_check: || Ok(()),
                },
                // `[R47-A-CRIT-01]` Witness 2: Reassociated `concat`/`extract` nibble-swap unscrambling
                MetaTheoremSpec {
                    id: "R47_SYM_INJ_EXTRACT_CONCAT_REASSOC_BYPASS",
                    title: "is_strict_sym_inj cross-premise reassociated concat/extract nibble-swap unscrambling",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const tag1 (_ BitVec 8))\n",
                        "(declare-const val1 (_ BitVec 8))\n",
                        "(declare-const tag2 (_ BitVec 8))\n",
                        "(declare-const val2 (_ BitVec 8))\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(concat ((_ extract 3 0) v) ((_ extract 7 4) v)))\n",
                        "(define-fun prem_frame ((t (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 16) ",
                        "(ite (= t #x00) (concat (concat #x00 ((_ extract 3 0) (broken_enc v))) ((_ extract 7 4) (broken_enc v))) ",
                        "(ite (= t #x01) (concat (concat #x01 ((_ extract 3 0) (broken_enc v))) ((_ extract 7 4) (broken_enc v))) #x0100)))\n",
                    ),
                    premises: vec![
                        ("p_t1", "(or (= tag1 #x00) (= tag1 #x01))"),
                        ("p_t2", "(or (= tag2 #x00) (= tag2 #x01))"),
                        ("p_eq", "(= (prem_frame tag1 val1) (prem_frame tag2 val2))"),
                    ],
                    lhs_expr: "val1",
                    rhs_expr: "val2",
                    branch_guards: vec![("t0", "(= tag1 #x00)"), ("t1", "(= tag1 #x01)")],
                    live_rust_check: || Ok(()),
                },
                // `[R47-B-CRIT-01]` Counterexample 1A: 128-way colliding `broken_enc` rescued via `(bvadd (bvand v #xfe) (broken_enc v))`
                MetaTheoremSpec {
                    id: "R47_POC_SYM_INJ_BVADD_COLLIDING_ENC_BYPASS",
                    title: "is_strict_sym_inj cross-premise post-compensating 128-way colliding broken_enc via bvadd",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const tag1 (_ BitVec 8))\n",
                        "(declare-const val1 (_ BitVec 8))\n",
                        "(declare-const tag2 (_ BitVec 8))\n",
                        "(declare-const val2 (_ BitVec 8))\n",
                        "(define-fun valid_tv ((t (_ BitVec 8)) (v (_ BitVec 8))) Bool ",
                        "(or (and (= t #x00) (bvult v #x80)) (and (bvuge t #x80) (= t v))))\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (= ((_ extract 0 0) v) #b0) #x02 #x03))\n",
                        "(define-fun prem_frame ((t (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 16) ",
                        "(ite (= t #x00) ",
                        "((_ zero_extend 8) (bvadd (bvand v #xfe) (broken_enc v))) ",
                        "((_ zero_extend 8) (bvadd (bvand t #xfe) (broken_enc t)))))\n",
                    ),
                    premises: vec![
                        ("p_v1", "(valid_tv tag1 val1)"),
                        ("p_v2", "(valid_tv tag2 val2)"),
                        ("p_eq", "(= (prem_frame tag1 val1) (prem_frame tag2 val2))"),
                    ],
                    lhs_expr: "val1",
                    rhs_expr: "val2",
                    branch_guards: vec![
                        ("r1_even", "(and (= tag1 #x00) (= ((_ extract 0 0) val1) #b0))"),
                        ("r1_odd", "(and (= tag1 #x00) (= ((_ extract 0 0) val1) #b1))"),
                        ("r2_hi", "(bvuge tag1 #x80)"),
                    ],
                    live_rust_check: || Ok(()),
                },
                // `[R47-B-CRIT-01]` Counterexample 1B: `concat`/`extract` bit-scrambling + nibble-swapping `unscr_swap`
                MetaTheoremSpec {
                    id: "R47_POC_SYM_INJ_EXTRACT_CONCAT_UNSCR_BYPASS",
                    title: "is_strict_sym_inj cross-premise concat/extract bit-scrambling with nibble-swapping unscr_swap",
                    logic: "QF_BV",
                    declarations: concat!(
                        "(declare-const tag1 (_ BitVec 8))\n",
                        "(declare-const val1 (_ BitVec 8))\n",
                        "(declare-const tag2 (_ BitVec 8))\n",
                        "(declare-const val2 (_ BitVec 8))\n",
                        "(define-fun valid_tv ((t (_ BitVec 8)) (v (_ BitVec 8))) Bool ",
                        "(or (and (= t #x00) (bvult v #x80)) (and (bvuge t #x80) (= t v))))\n",
                        "(define-fun broken_enc ((v (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult v #x80) ",
                        "(concat #b0 (concat ((_ extract 3 0) v) ((_ extract 6 4) v))) ",
                        "(concat #b1 (concat ((_ extract 5 0) v) ((_ extract 6 6) v)))))\n",
                        "(define-fun unscr_swap ((w (_ BitVec 8))) (_ BitVec 8) ",
                        "(ite (bvult w #x80) ",
                        "(concat ((_ extract 6 3) w) (concat #b0 ((_ extract 2 0) w))) ",
                        "(concat ((_ extract 4 1) w) (concat #b1 (concat ((_ extract 0 0) w) ((_ extract 6 5) w))))))\n",
                        "(define-fun prem_frame ((t (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 16) ",
                        "(ite (= t #x00) (concat #x00 (unscr_swap (broken_enc v))) (concat t (unscr_swap (broken_enc t)))))\n",
                    ),
                    premises: vec![
                        ("p_v1", "(valid_tv tag1 val1)"),
                        ("p_v2", "(valid_tv tag2 val2)"),
                        ("p_eq", "(= (prem_frame tag1 val1) (prem_frame tag2 val2))"),
                    ],
                    lhs_expr: "val1",
                    rhs_expr: "val2",
                    branch_guards: vec![
                        ("r1", "(= tag1 #x00)"),
                        ("r2", "(bvuge tag1 #x80)"),
                    ],
                    live_rust_check: || Ok(()),
                },
            ] {
                assert!(
                    verify_4gate_smt_meta_theorem(&z3_bin, &bad_r47_spec, None).is_err(),
                    "Falsely accepted Round-47 SMT bypass {}",
                    bad_r47_spec.id
                );
            }
        }
    }
}
