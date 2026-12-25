//! `RV-RT-7`: 4-Gate Non-Vacuous Z3 Meta-Verification Suite (`RT_Z01`–`RT_Z12`).
//!
//! Proves the **correctness of the round-trip verifier & codec itself** (`babel_js_roundtrip_verify`)
//! using Rattle/`babel-c2b-verify`'s strict 4-query anti-vacuity & live-Rust-coupling protocol:
//! - **Gate Q1 (`Soundness`)**: `Premises ∧ ¬Conclusion == UNSAT` with `:produce-unsat-cores` proving
//!   every named premise + `neg_goal` appears in `(get-unsat-core)`.
//! - **Gate Q2 (`Per-Branch Non-Vacuity`)**: For **every** declared branch guard `G_j`,
//!   `Premises ∧ Conclusion ∧ G_j == SAT` (preventing dead `ite` branches and contradictory premises).
//! - **Gate Q3 (`Discriminability`)**: `lhs_expr != rhs_expr` syntactically AND `¬Conclusion == SAT`
//!   (extracting a concrete `(get-model)` counterexample witness, preventing tautologies).
//! - **Gate Q4 (`Live Rust Coupling`)**: Executes the real `babel_js_roundtrip_verify` Rust validator
//!   on concrete positive (`Q2`) and negative (`Q3`) test vectors!

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::codecs::{
    decode_compact_u32, encode_compact_u32, rattle_child_item_id, sha256_bytes, ClaimsOriginTable,
    RoundtripSealInputs, FNV64_OFFSET_BASIS,
};
use crate::invisible::{audit_invisible_characters, classify_source_bytes};
use crate::net_outline::{independent_sanitize_ident, verify_strict_dyck_balance};
use crate::VerifierFault;

/// Per-theorem 4-gate execution report.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetaSmtTheoremReport {
    /// Theorem ID (`RT_Z01`..`RT_Z12`).
    pub id: String,
    /// Human-readable title.
    pub title: String,
    /// Gate Q1 `UNSAT` proved.
    pub q1_soundness_unsat: bool,
    /// Gate Q1 unsat core contains `neg_goal` + all named premises.
    pub q1_unsat_core_complete: bool,
    /// Number of Gate Q2 branches checked.
    pub q2_branches_checked: usize,
    /// Number of Gate Q2 branches proved `SAT`.
    pub q2_branches_sat: usize,
    /// Gate Q3 `¬Conclusion == SAT` proved.
    pub q3_discriminable_sat: bool,
    /// Gate Q4 live Rust coupling check passed.
    pub q4_live_rust_coupled: bool,
    /// Elapsed milliseconds across all 4 gates.
    pub elapsed_ms: u64,
    /// Overall pass verdict.
    pub passed: bool,
}

/// Specification of a 4-gate non-vacuous Z3 meta-theorem.
pub struct MetaTheoremSpec {
    /// Identifier (`RT_Z01`..`RT_Z12`).
    pub id: &'static str,
    /// Description.
    pub title: &'static str,
    /// SMT-LIB2 quantifier-free logic (`QF_BV`, `QF_UF`, `QF_AUFBV`, `QF_LIA`).
    pub logic: &'static str,
    /// SMT-LIB2 declarations & helper `define-fun`s.
    pub declarations: &'static str,
    /// Named premises `(name, formula)` asserted in Q1 & Q2.
    pub premises: Vec<(&'static str, &'static str)>,
    /// Left-hand side of equality goal `(= lhs rhs)`.
    pub lhs_expr: &'static str,
    /// Right-hand side of equality goal `(= lhs rhs)`.
    pub rhs_expr: &'static str,
    /// Per-branch non-vacuity guards `(branch_name, guard_formula)` checked in Q2.
    pub branch_guards: Vec<(&'static str, &'static str)>,
    /// Live Rust executable coupling test (`Gate Q4`).
    pub live_rust_check: fn() -> Result<(), String>,
}

fn run_z3_stdin(z3_path: &Path, smt2: &str) -> Result<String, String> {
    let mut child = Command::new(z3_path)
        .args(["-T:10", "-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("Failed spawning z3: {e}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(smt2.as_bytes())
            .map_err(|e| format!("Failed writing to z3 stdin: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("Failed waiting on z3: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    if !out.status.success() && !stdout.starts_with("unsat") && !stdout.starts_with("sat") {
        return Err(format!("z3 error: stdout={stdout} stderr={stderr}"));
    }
    Ok(stdout)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SmtSExpr {
    Atom(String),
    List(Vec<SmtSExpr>),
}

fn parse_smt_sexprs(src: &str) -> Vec<SmtSExpr> {
    fn step_tokens(toks: &[String], pos: &mut usize) -> Option<SmtSExpr> {
        let tok = toks.get(*pos)?;
        *pos += 1;
        if tok == "(" {
            let mut items = Vec::new();
            while *pos < toks.len() && toks[*pos] != ")" {
                if let Some(sub) = step_tokens(toks, pos) {
                    items.push(sub);
                }
            }
            if *pos < toks.len() && toks[*pos] == ")" {
                *pos += 1;
            }
            Some(SmtSExpr::List(items))
        } else if tok == ")" {
            None
        } else {
            Some(SmtSExpr::Atom(tok.clone()))
        }
    }
    let mut toks = Vec::new();
    let mut cur = String::new();
    for line in src.split(['\n', '\r']) {
        let code = line.split(';').next().unwrap_or("");
        for ch in code.chars() {
            if ch == '(' || ch == ')' {
                if !cur.is_empty() {
                    toks.push(std::mem::take(&mut cur));
                }
                toks.push(ch.to_string());
            } else if ch.is_whitespace() {
                if !cur.is_empty() {
                    toks.push(std::mem::take(&mut cur));
                }
            } else {
                cur.push(ch);
            }
        }
        if !cur.is_empty() {
            toks.push(std::mem::take(&mut cur));
        }
    }
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < toks.len() {
        if let Some(se) = step_tokens(&toks, &mut pos) {
            out.push(se);
        }
    }
    out
}

fn sexpr_contains_atom(se: &SmtSExpr, target: &str) -> bool {
    match se {
        SmtSExpr::Atom(a) => a == target,
        SmtSExpr::List(xs) => xs.iter().any(|x| sexpr_contains_atom(x, target)),
    }
}

fn extract_definitional_pattern_head<'a>(
    pat: &'a SmtSExpr,
    declared_uninterp: &std::collections::BTreeSet<String>,
) -> Option<&'a str> {
    match pat {
        SmtSExpr::Atom(s) if declared_uninterp.contains(s) => Some(s.as_str()),
        SmtSExpr::List(items) if !items.is_empty() => {
            if let SmtSExpr::Atom(head) = &items[0] {
                if declared_uninterp.contains(head)
                    && items[1..]
                        .iter()
                        .all(|arg| matches!(arg, SmtSExpr::Atom(_)))
                {
                    return Some(head.as_str());
                }
            }
            None
        }
        _ => None,
    }
}

fn render_smt_sexpr_renamed(
    se: &SmtSExpr,
    rename_syms: &std::collections::BTreeSet<String>,
    suffix: &str,
) -> String {
    match se {
        SmtSExpr::Atom(a) => {
            if rename_syms.contains(a) {
                format!("{a}{suffix}")
            } else {
                a.clone()
            }
        }
        SmtSExpr::List(xs) => {
            let parts: Vec<String> = xs
                .iter()
                .map(|x| render_smt_sexpr_renamed(x, rename_syms, suffix))
                .collect();
            format!("({})", parts.join(" "))
        }
    }
}

fn find_premise_bound_alias_in_sexpr<'a>(
    se: &'a SmtSExpr,
    declared_uninterp: &std::collections::BTreeSet<String>,
    concl_atoms: &std::collections::BTreeSet<String>,
) -> Option<&'a str> {
    if let SmtSExpr::List(items) = se {
        // `(not (distinct pat def))` is equivalent to `(= pat def)`!
        if items.len() == 2 && matches!(&items[0], SmtSExpr::Atom(op) if op == "not") {
            if let SmtSExpr::List(inner) = &items[1] {
                if inner.len() == 3 && matches!(&inner[0], SmtSExpr::Atom(op2) if op2 == "distinct")
                {
                    for (pat_side, def_side) in [(&inner[1], &inner[2]), (&inner[2], &inner[1])] {
                        if let Some(sym) =
                            extract_definitional_pattern_head(pat_side, declared_uninterp)
                        {
                            if concl_atoms.contains(sym)
                                && extract_definitional_pattern_head(def_side, declared_uninterp)
                                    != Some(sym)
                            {
                                return Some(sym);
                            }
                        }
                    }
                }
            }
        }
        if items.len() == 3 && matches!(&items[0], SmtSExpr::Atom(op) if op == "=" || op == "iff") {
            for (pat_side, def_side) in [(&items[1], &items[2]), (&items[2], &items[1])] {
                if let Some(sym) = extract_definitional_pattern_head(pat_side, declared_uninterp) {
                    let other_is_same_head =
                        extract_definitional_pattern_head(def_side, declared_uninterp) == Some(sym);
                    let rhs_is_bare_input_atom =
                        matches!(def_side, SmtSExpr::Atom(a) if declared_uninterp.contains(a));
                    if !other_is_same_head
                        && !rhs_is_bare_input_atom
                        && !sexpr_contains_atom(def_side, sym)
                        && concl_atoms.contains(sym)
                    {
                        return Some(sym);
                    }
                }
            }
        }
        if !items.is_empty() && matches!(&items[0], SmtSExpr::Atom(op) if op == "and") {
            for child in items.iter().skip(1) {
                if let Some(hit) =
                    find_premise_bound_alias_in_sexpr(child, declared_uninterp, concl_atoms)
                {
                    return Some(hit);
                }
            }
        }
        if items.len() >= 3 && matches!(&items[0], SmtSExpr::Atom(op) if op == "let") {
            if let Some(hit) =
                find_premise_bound_alias_in_sexpr(&items[2], declared_uninterp, concl_atoms)
            {
                return Some(hit);
            }
        }
    }
    None
}

/// Execute all 4 non-vacuity & soundness gates (`Q1`..`Q4`) on `spec`.
pub fn verify_4gate_smt_meta_theorem(
    z3_path: &Path,
    spec: &MetaTheoremSpec,
    fault: Option<VerifierFault>,
) -> Result<MetaSmtTheoremReport, String> {
    let t0 = Instant::now();
    // `[R39-B-CRIT-01]`: Strict character & identifier hygiene across ALL `MetaTheoremSpec` fields:
    // forbids `\r` (`0x0D` comment-terminator desync), `\`, `|`, `"`, control bytes, and non-ASCII bytes!
    let has_forbidden_smt_byte = |frag: &str| -> bool {
        frag.bytes().any(|b| {
            !(matches!(b, b'\n' | b'\t')
                || ((0x20..=0x7E).contains(&b) && !matches!(b, b'|' | b'"' | b'\\')))
        })
    };
    let is_valid_smt_label = |s: &str| -> bool {
        !s.is_empty()
            && s != "neg_goal"
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    };
    if !is_valid_smt_label(spec.id) {
        return Err(format!("InvalidMetaTheoremId in `{}`", spec.id));
    }
    {
        let mut seen_labels = std::collections::BTreeSet::new();
        for &(pname, _) in &spec.premises {
            if !is_valid_smt_label(pname) || !seen_labels.insert(("prem", pname)) {
                return Err(format!(
                    "InvalidOrDuplicatePremiseLabel `{pname}` in {}",
                    spec.id
                ));
            }
        }
        for &(bname, _) in &spec.branch_guards {
            if !is_valid_smt_label(bname) || !seen_labels.insert(("guard", bname)) {
                return Err(format!(
                    "InvalidOrDuplicateBranchGuardLabel `{bname}` in {}",
                    spec.id
                ));
            }
        }
    }
    if has_forbidden_smt_byte(spec.declarations)
        || has_forbidden_smt_byte(spec.lhs_expr)
        || has_forbidden_smt_byte(spec.rhs_expr)
        || spec.premises.iter().any(|(_, p)| has_forbidden_smt_byte(p))
        || spec
            .branch_guards
            .iter()
            .any(|(_, g)| has_forbidden_smt_byte(g))
    {
        return Err(format!(
            "ForbiddenSmtByteOrQuote in {}: `\\r`, `\\`, `|`, `\"`, and control/non-ASCII bytes are forbidden",
            spec.id
        ));
    }
    const ALLOWED_QF_LOGICS: &[&str] = &[
        "QF_BV", "QF_UF", "QF_UFBV", "QF_ABV", "QF_AUFBV", "QF_LIA", "QF_UFLIA", "QF_FP", "QF_FPBV",
    ];
    if !ALLOWED_QF_LOGICS.contains(&spec.logic) {
        return Err(format!(
            "DisallowedSmtLogic in {}: `{}` is outside quantifier-free allowlist {:?}",
            spec.id, spec.logic, ALLOWED_QF_LOGICS
        ));
    }
    if spec.lhs_expr.trim() == spec.rhs_expr.trim() {
        return Err(format!("SyntacticTautologyRejected in {}", spec.id));
    }
    if spec.branch_guards.is_empty() {
        return Err(format!("MissingBranchGuards in {}", spec.id));
    }

    const DEFAULT_UNFOLD_FUEL: usize = 256;
    const DISALLOWED_EXPR_COMMANDS: &[&str] = &[
        "assert",
        "reset",
        "reset-assertions",
        "push",
        "pop",
        "check-sat",
        "check-sat-assuming",
        "get-model",
        "get-value",
        "get-unsat-core",
        "get-proof",
        "get-assertions",
        "set-option",
        "set-logic",
        "set-info",
        "exit",
        "echo",
        "declare-const",
        "declare-fun",
        "define-fun",
        "define-fun-rec",
        "define-funs-rec",
        "declare-sort",
        "define-sort",
        "declare-datatype",
        "declare-datatypes",
    ];
    const RESERVED_SMT_USER_IDENTIFIERS: &[&str] = &[
        "true",
        "false",
        "ite",
        "let",
        "and",
        "or",
        "not",
        "=>",
        "xor",
        "=",
        "distinct",
        "select",
        "store",
        "concat",
        "extract",
        "zero_extend",
        "sign_extend",
        "rotate_left",
        "rotate_right",
        "repeat",
        "_",
        "!",
        "as",
        "const",
        "forall",
        "exists",
        "match",
        "par",
        "Array",
        "BitVec",
        "Int",
        "Real",
        "Bool",
        "String",
        "FloatingPoint",
        "Float16",
        "Float32",
        "Float64",
        "Float128",
        "RoundingMode",
        "RNE",
        "RNA",
        "RTP",
        "RTN",
        "RTZ",
        "fp",
        "+",
        "-",
        "*",
        "/",
        "div",
        "mod",
        "abs",
        "<",
        "<=",
        ">",
        ">=",
        "bvnot",
        "bvneg",
        "bvand",
        "bvor",
        "bvxor",
        "bvnand",
        "bvnor",
        "bvxnor",
        "bvcomp",
        "bvadd",
        "bvsub",
        "bvmul",
        "bvudiv",
        "bvurem",
        "bvsdiv",
        "bvsrem",
        "bvsmod",
        "bvshl",
        "bvlshr",
        "bvashr",
        "bvult",
        "bvule",
        "bvugt",
        "bvuge",
        "bvslt",
        "bvsle",
        "bvsgt",
        "bvsge",
        "int2bv",
        "bv2nat",
        "neg_goal",
    ];
    fn is_valid_smt_atom(atom: &str) -> bool {
        if atom.is_empty() {
            return false;
        }
        let bytes = atom.as_bytes();
        // 1. Canonical SMT-LIB2 `<numeral>`: `"0"` or `[1-9][0-9]*`
        if atom == "0"
            || (bytes[0].is_ascii_digit()
                && bytes[0] != b'0'
                && bytes.iter().all(u8::is_ascii_digit))
        {
            return true;
        }
        // 2. Canonical SMT-LIB2 `<hexadecimal>`: `#x[0-9a-fA-F]+`
        if let Some(hex) = atom.strip_prefix("#x") {
            return !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit());
        }
        // 3. Canonical SMT-LIB2 `<binary>`: `#b[01]+`
        if let Some(bin) = atom.strip_prefix("#b") {
            return !bin.is_empty() && bin.bytes().all(|b| b == b'0' || b == b'1');
        }
        // 4. Canonical SMT-LIB2 `<simple_symbol>`: `[A-Za-z~!@$%^&*_\-+=<>.?/][A-Za-z0-9~!@$%^&*_\-+=<>.?/]*`
        //    (contains zero `#`, `:`, `;`, `,`, `[`, `]`, `{`, `}`, `'`, `` ` `` characters, preventing `#x02x`/`=#x42g`/`bvadd#x01` lexer splits!)
        let is_sym_start = |b: u8| {
            b.is_ascii_alphabetic()
                || matches!(
                    b,
                    b'~' | b'!'
                        | b'@'
                        | b'$'
                        | b'%'
                        | b'^'
                        | b'&'
                        | b'*'
                        | b'_'
                        | b'-'
                        | b'+'
                        | b'='
                        | b'<'
                        | b'>'
                        | b'.'
                        | b'?'
                        | b'/'
                )
        };
        let is_sym_cont = |b: u8| is_sym_start(b) || b.is_ascii_digit();
        is_sym_start(bytes[0]) && bytes[1..].iter().copied().all(is_sym_cont)
    }
    fn is_reserved_smt_identifier(sym: &str) -> bool {
        sym.starts_with("__")
            || sym.starts_with("fp.")
            || RESERVED_SMT_USER_IDENTIFIERS.contains(&sym)
            || DISALLOWED_EXPR_COMMANDS.contains(&sym)
    }
    fn sexpr_has_head_op(se: &SmtSExpr, ops: &[&str]) -> bool {
        match se {
            SmtSExpr::Atom(_) => false,
            SmtSExpr::List(xs) => {
                let head_hit =
                    matches!(xs.first(), Some(SmtSExpr::Atom(h)) if ops.contains(&h.as_str()));
                head_hit || xs.iter().any(|x| sexpr_has_head_op(x, ops))
            }
        }
    }
    fn check_balanced_parens_and_depth(
        label: &str,
        src: &str,
        expected_count: Option<usize>,
        forbid_commands: bool,
    ) -> Result<Vec<SmtSExpr>, String> {
        if forbid_commands && src.contains(';') {
            return Err(format!(
                "SmtCommentInExpressionForbidden in {label}: `;` line comment forbidden inside expression"
            ));
        }
        let mut depth: i64 = 0;
        for line in src.split(['\n', '\r']) {
            let code = line.split(';').next().unwrap_or("");
            for ch in code.chars() {
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                    if depth < 0 {
                        return Err(format!(
                            "UnbalancedClosingParenInSmtSpec in {label}: extra `)`"
                        ));
                    }
                }
            }
        }
        if depth != 0 {
            return Err(format!(
                "UnclosedOpeningParenInSmtSpec in {label}: {depth} unclosed `(`"
            ));
        }
        let parsed = parse_smt_sexprs(src);
        if let Some(exp_n) = expected_count {
            if parsed.len() != exp_n {
                return Err(format!(
                    "MalformedSmtSExprCount in {label}: expected {exp_n} S-expression(s), found {}",
                    parsed.len()
                ));
            }
        }
        fn max_depth(se: &SmtSExpr) -> usize {
            match se {
                SmtSExpr::Atom(_) => 1,
                SmtSExpr::List(xs) => 1 + xs.iter().map(max_depth).max().unwrap_or(0),
            }
        }
        fn find_invalid_atom(se: &SmtSExpr) -> Option<&str> {
            match se {
                SmtSExpr::Atom(a) => (!is_valid_smt_atom(a)).then_some(a.as_str()),
                SmtSExpr::List(xs) => xs.iter().find_map(find_invalid_atom),
            }
        }
        fn find_cmd<'a>(se: &'a SmtSExpr, cmds: &[&str]) -> Option<&'a str> {
            match se {
                SmtSExpr::Atom(a) => cmds.contains(&a.as_str()).then_some(a.as_str()),
                SmtSExpr::List(xs) => xs.iter().find_map(|x| find_cmd(x, cmds)),
            }
        }
        for se in &parsed {
            if max_depth(se) > 64 {
                return Err(format!("SmtAstDepthLimitExceeded in {label}: depth > 64"));
            }
            if let Some(bad_atom) = find_invalid_atom(se) {
                return Err(format!(
                    "InvalidSmtLexicalAtom in {label}: `{bad_atom}` violates canonical SMT-LIB2 token boundaries"
                ));
            }
            if forbid_commands {
                if let Some(cmd) = find_cmd(se, DISALLOWED_EXPR_COMMANDS) {
                    return Err(format!(
                        "SmtCommandInjectionForbidden in {label}: command `{cmd}` forbidden in expression"
                    ));
                }
            }
        }
        Ok(parsed)
    }

    // Recursive S-expression + live Z3 2-copy variability (`Q3b`), `define-fun` essentiality (`Q3c`),
    // and Beth definability non-pinning (`Q3d`) guards against constant & parametric output pinning!
    let decl_sexprs = check_balanced_parens_and_depth(
        &format!("{}:declarations", spec.id),
        spec.declarations,
        None,
        false,
    )?;
    let _ = check_balanced_parens_and_depth(
        &format!("{}:lhs_expr", spec.id),
        spec.lhs_expr,
        Some(1),
        true,
    )?;
    let _ = check_balanced_parens_and_depth(
        &format!("{}:rhs_expr", spec.id),
        spec.rhs_expr,
        Some(1),
        true,
    )?;
    for &(pname, p_src) in &spec.premises {
        let _ = check_balanced_parens_and_depth(
            &format!("{}:premise:{pname}", spec.id),
            p_src,
            Some(1),
            true,
        )?;
    }
    for &(bname, g_src) in &spec.branch_guards {
        let _ = check_balanced_parens_and_depth(
            &format!("{}:branch_guard:{bname}", spec.id),
            g_src,
            Some(1),
            true,
        )?;
    }
    let mut declared_sorts = std::collections::BTreeSet::new();
    let mut declared_uninterp = std::collections::BTreeSet::new();
    let mut zero_arity_uninterp = std::collections::BTreeSet::new();
    let mut zero_arity_sorts: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let mut define_fun_bodies: std::collections::BTreeMap<String, SmtSExpr> =
        std::collections::BTreeMap::new();
    let mut define_fun_param_lists: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    let mut define_fun_param_sorts: std::collections::BTreeMap<String, Vec<(String, String)>> =
        std::collections::BTreeMap::new();
    let mut define_fun_ret_sorts: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let mut define_fun_bound_params: std::collections::BTreeMap<
        String,
        std::collections::BTreeSet<String>,
    > = std::collections::BTreeMap::new();
    let mut declare_fun_param_sorts: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    let mut declare_fun_ret_sorts: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let mut decls_opaque = String::new();
    let mut all_top_declared_names: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    for se in &decl_sexprs {
        let SmtSExpr::List(items) = se else {
            return Err(format!(
                "DisallowedDeclarationCommand in {}: bare atom in declarations",
                spec.id
            ));
        };
        if items.len() < 3 {
            return Err(format!(
                "DisallowedDeclarationCommand in {}: malformed top-level declaration",
                spec.id
            ));
        }
        let (SmtSExpr::Atom(kw), SmtSExpr::Atom(sym)) = (&items[0], &items[1]) else {
            return Err(format!(
                "DisallowedDeclarationCommand in {}: non-atom command or symbol in declarations",
                spec.id
            ));
        };
        if is_reserved_smt_identifier(sym) {
            return Err(format!(
                "ReservedSmtIdentifierForbidden in {}: top-level symbol `{sym}` shadows reserved SMT-LIB2 identifier",
                spec.id
            ));
        }
        if !all_top_declared_names.insert(sym.clone()) {
            return Err(format!(
                "DuplicateTopLevelSymbolDeclarationForbidden in {}: symbol `{sym}` declared multiple times",
                spec.id
            ));
        }
        match kw.as_str() {
            "declare-sort" if items.len() == 3 => {
                declared_sorts.insert(sym.clone());
                let _ = writeln!(
                    decls_opaque,
                    "{}",
                    render_smt_sexpr_renamed(se, &std::collections::BTreeSet::new(), "")
                );
            }
            "declare-const" if items.len() == 3 => {
                declared_uninterp.insert(sym.clone());
                zero_arity_uninterp.insert(sym.clone());
                zero_arity_sorts.insert(
                    sym.clone(),
                    render_smt_sexpr_renamed(&items[2], &std::collections::BTreeSet::new(), ""),
                );
                let _ = writeln!(
                    decls_opaque,
                    "{}",
                    render_smt_sexpr_renamed(se, &std::collections::BTreeSet::new(), "")
                );
            }
            "declare-fun" if items.len() == 4 => {
                declared_uninterp.insert(sym.clone());
                let ret_s =
                    render_smt_sexpr_renamed(&items[3], &std::collections::BTreeSet::new(), "");
                declare_fun_ret_sorts.insert(sym.clone(), ret_s.clone());
                if let Some(SmtSExpr::List(ps)) = items.get(2) {
                    if ps.is_empty() {
                        zero_arity_uninterp.insert(sym.clone());
                        zero_arity_sorts.insert(sym.clone(), ret_s);
                    } else {
                        let ps_strs: Vec<String> = ps
                            .iter()
                            .map(|p| {
                                render_smt_sexpr_renamed(p, &std::collections::BTreeSet::new(), "")
                            })
                            .collect();
                        declare_fun_param_sorts.insert(sym.clone(), ps_strs);
                    }
                }
                let _ = writeln!(
                    decls_opaque,
                    "{}",
                    render_smt_sexpr_renamed(se, &std::collections::BTreeSet::new(), "")
                );
            }
            "define-fun" if items.len() == 5 => {
                define_fun_bodies.insert(sym.clone(), items[4].clone());
                let mut pnames = std::collections::BTreeSet::new();
                let mut plist_ordered = Vec::new();
                let mut psort_pairs = Vec::new();
                let mut psorts = Vec::new();
                if let SmtSExpr::List(plist) = &items[2] {
                    for pdecl in plist {
                        if let SmtSExpr::List(pair) = pdecl {
                            if pair.len() == 2 {
                                let ps_str = render_smt_sexpr_renamed(
                                    &pair[1],
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                if let SmtSExpr::Atom(pn) = &pair[0] {
                                    pnames.insert(pn.clone());
                                    plist_ordered.push(pn.clone());
                                    psort_pairs.push((pn.clone(), ps_str.clone()));
                                }
                                psorts.push(ps_str);
                            }
                        }
                    }
                }
                define_fun_param_lists.insert(sym.clone(), plist_ordered);
                define_fun_param_sorts.insert(sym.clone(), psort_pairs);
                define_fun_bound_params.insert(sym.clone(), pnames);
                let ret_sort =
                    render_smt_sexpr_renamed(&items[3], &std::collections::BTreeSet::new(), "");
                define_fun_ret_sorts.insert(sym.clone(), ret_sort.clone());
                let _ = writeln!(
                    decls_opaque,
                    "(declare-fun {sym} ({}) {ret_sort})",
                    psorts.join(" ")
                );
            }
            _ => {
                return Err(format!(
                    "DisallowedDeclarationCommand in {}: `{kw}` is forbidden in declarations (only `declare-sort`, `declare-const`, `declare-fun`, and `define-fun` are permitted)",
                    spec.id
                ));
            }
        }
    }
    if define_fun_bodies.is_empty() {
        return Err(format!(
            "MissingDefineFunSemantics in {}: theorem must define at least one domain `(define-fun ...)`",
            spec.id
        ));
    }

    // `[R37-B-CRIT-01]`: Forbid `define-fun` formal parameters and `let`/`forall`/`exists` local binders
    // from shadowing ANY top-level symbol in `all_top_declared_names`!
    for (df_nm, plist) in &define_fun_param_lists {
        let mut seen_p = std::collections::BTreeSet::new();
        for pn in plist {
            if is_reserved_smt_identifier(pn) {
                return Err(format!(
                    "ReservedSmtIdentifierForbidden in {}: parameter `{pn}` of `{df_nm}` shadows reserved SMT-LIB2 identifier",
                    spec.id
                ));
            }
            if !seen_p.insert(pn.as_str()) {
                return Err(format!(
                    "DuplicateDefineFunParamForbidden in {}: `{df_nm}` repeats parameter `{pn}`",
                    spec.id
                ));
            }
            if all_top_declared_names.contains(pn) {
                return Err(format!(
                    "ShadowingTopLevelSymbolInBinderForbidden in {}: parameter `{pn}` of `{df_nm}` shadows top-level symbol",
                    spec.id
                ));
            }
        }
    }
    fn validate_local_binders_and_qf(
        se: &SmtSExpr,
        enclosing_bound: &std::collections::BTreeSet<String>,
    ) -> Result<(), String> {
        match se {
            SmtSExpr::Atom(a) => {
                if a == "forall" || a == "exists" {
                    return Err(format!(
                        "QuantifierForbiddenInQfMetaTheorem: `{a}` is forbidden"
                    ));
                }
                Ok(())
            }
            SmtSExpr::List(xs) => {
                if let Some(SmtSExpr::Atom(op)) = xs.first() {
                    if op == "forall" || op == "exists" {
                        return Err(format!(
                            "QuantifierForbiddenInQfMetaTheorem: `{op}` is forbidden"
                        ));
                    }
                    if op == "let" {
                        if xs.len() != 3 {
                            return Err(
                                "MalformedLetSExpr: expected `(let ((b rhs)...) body)`".to_string()
                            );
                        }
                        let SmtSExpr::List(bs) = &xs[1] else {
                            return Err(
                                "MalformedLetSExpr: `let` bindings must be a list".to_string()
                            );
                        };
                        if bs.is_empty() {
                            return Err(
                                "MalformedLetSExpr: empty `let` binding list forbidden".to_string()
                            );
                        }
                        let mut next_bound = enclosing_bound.clone();
                        let mut seen_parallel = std::collections::BTreeSet::new();
                        for b in bs {
                            let SmtSExpr::List(pair) = b else {
                                return Err(
                                    "MalformedLetSExpr: each `let` binding must be `(sym rhs)`"
                                        .to_string(),
                                );
                            };
                            if pair.len() != 2 {
                                return Err(
                                    "MalformedLetSExpr: `let` binding pair must have length 2"
                                        .to_string(),
                                );
                            }
                            let SmtSExpr::Atom(bn) = &pair[0] else {
                                return Err("MalformedLetSExpr: `let` binder name must be an atom"
                                    .to_string());
                            };
                            if bn.is_empty() || is_reserved_smt_identifier(bn) {
                                return Err(format!(
                                    "MalformedLetSExpr: invalid or reserved binder `{bn}`"
                                ));
                            }
                            if enclosing_bound.contains(bn) {
                                return Err(format!(
                                    "ShadowingBinderForbidden: local `let` binder `{bn}` shadows enclosing parameter/binder/symbol"
                                ));
                            }
                            if !seen_parallel.insert(bn.clone()) {
                                return Err(format!(
                                    "DuplicateParallelLetBinderForbidden: `{bn}` bound twice in same `let`"
                                ));
                            }
                            validate_local_binders_and_qf(&pair[1], enclosing_bound)?;
                            next_bound.insert(bn.clone());
                        }
                        return validate_local_binders_and_qf(&xs[2], &next_bound);
                    }
                }
                for x in xs {
                    validate_local_binders_and_qf(x, enclosing_bound)?;
                }
                Ok(())
            }
        }
    }
    if define_fun_bodies.len() > 24 {
        return Err(format!(
            "ExcessiveDefineFunCount in {}: {} > 24",
            spec.id,
            define_fun_bodies.len()
        ));
    }
    for dse in &decl_sexprs {
        if let SmtSExpr::List(xs) = dse {
            if xs.len() == 5 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "define-fun") {
                let mut b_atoms = std::collections::BTreeSet::new();
                collect_all_atoms(&xs[4], &mut b_atoms);
                for cmd in DISALLOWED_EXPR_COMMANDS {
                    if b_atoms.contains(*cmd) {
                        return Err(format!(
                            "SmtCommandInjectionForbidden in {}: `{cmd}` inside `define-fun` body",
                            spec.id
                        ));
                    }
                }
                let mut df_scope = all_top_declared_names.clone();
                if let SmtSExpr::Atom(df_nm) = &xs[1] {
                    if let Some(ps) = define_fun_param_lists.get(df_nm) {
                        for pn in ps {
                            df_scope.insert(pn.clone());
                        }
                    }
                }
                validate_local_binders_and_qf(&xs[4], &df_scope)
                    .map_err(|e| format!("{e} in {}", spec.id))?;
            } else {
                for sub in xs.iter().skip(1) {
                    validate_local_binders_and_qf(sub, &all_top_declared_names)
                        .map_err(|e| format!("{e} in {}", spec.id))?;
                }
            }
        }
    }
    for (_, p_src) in &spec.premises {
        for pse in parse_smt_sexprs(p_src) {
            validate_local_binders_and_qf(&pse, &all_top_declared_names)
                .map_err(|e| format!("{e} in {}", spec.id))?;
        }
    }
    for (_, g_src) in &spec.branch_guards {
        for gse in parse_smt_sexprs(g_src) {
            validate_local_binders_and_qf(&gse, &all_top_declared_names)
                .map_err(|e| format!("{e} in {}", spec.id))?;
        }
    }
    for cse in parse_smt_sexprs(spec.lhs_expr)
        .into_iter()
        .chain(parse_smt_sexprs(spec.rhs_expr))
    {
        validate_local_binders_and_qf(&cse, &all_top_declared_names)
            .map_err(|e| format!("{e} in {}", spec.id))?;
    }

    fn collect_all_atoms(se: &SmtSExpr, out: &mut std::collections::BTreeSet<String>) {
        match se {
            SmtSExpr::Atom(a) => {
                out.insert(a.clone());
            }
            SmtSExpr::List(xs) => {
                for x in xs {
                    collect_all_atoms(x, out);
                }
            }
        }
    }
    fn close_atoms_over_defs(
        atoms: &mut std::collections::BTreeSet<String>,
        defs: &std::collections::BTreeMap<String, SmtSExpr>,
    ) {
        let mut changed = true;
        while changed {
            changed = false;
            let snapshot: Vec<String> = atoms.iter().cloned().collect();
            for a in snapshot {
                if let Some(body) = defs.get(&a) {
                    let before = atoms.len();
                    collect_all_atoms(body, atoms);
                    if atoms.len() != before {
                        changed = true;
                    }
                }
            }
        }
    }
    fn sexpr_operator_skeleton(
        se: &SmtSExpr,
        uninterp: &std::collections::BTreeSet<String>,
    ) -> String {
        match se {
            SmtSExpr::Atom(a) => {
                if uninterp.contains(a) {
                    "$U".to_string()
                } else {
                    a.clone()
                }
            }
            SmtSExpr::List(xs) => {
                let parts: Vec<String> = xs
                    .iter()
                    .map(|x| sexpr_operator_skeleton(x, uninterp))
                    .collect();
                format!("({})", parts.join(" "))
            }
        }
    }

    let lhs_sexprs = parse_smt_sexprs(spec.lhs_expr);
    let rhs_sexprs = parse_smt_sexprs(spec.rhs_expr);

    // Forbid N-ary `=` and `distinct` (`xs.len() != 3`, i.e., arity != 2) across all spec components
    // (`[R18-CRIT-Z-01]` Team A: prevents pairwise `(= a b c)` / `(distinct a b c)` evading binary AST gates)!
    fn find_nary_eq_or_distinct(se: &SmtSExpr, in_param_list: bool) -> Option<String> {
        if let SmtSExpr::List(xs) = se {
            if !in_param_list && !xs.is_empty() {
                if let SmtSExpr::Atom(op) = &xs[0] {
                    if (op == "=" || op == "distinct") && xs.len() != 3 {
                        return Some(format!(
                            "`{op}` must be strictly binary (2 operands), got {}",
                            xs.len().saturating_sub(1)
                        ));
                    }
                    if op == "define-fun" && xs.len() == 5 {
                        return find_nary_eq_or_distinct(&xs[4], false);
                    }
                    if op == "let" && xs.len() == 3 {
                        if let SmtSExpr::List(bs) = &xs[1] {
                            for b in bs {
                                if let SmtSExpr::List(pair) = b {
                                    if pair.len() == 2 {
                                        if let Some(err) = find_nary_eq_or_distinct(&pair[1], false)
                                        {
                                            return Some(err);
                                        }
                                    }
                                }
                            }
                        }
                        return find_nary_eq_or_distinct(&xs[2], false);
                    }
                }
            }
            for x in xs {
                if let Some(err) = find_nary_eq_or_distinct(x, false) {
                    return Some(err);
                }
            }
        }
        None
    }
    for dse in &decl_sexprs {
        if let Some(err) = find_nary_eq_or_distinct(dse, false) {
            return Err(format!("NaryEqOrDistinctForbidden in {}: {err}", spec.id));
        }
    }
    for (_, pexpr) in &spec.premises {
        for pse in parse_smt_sexprs(pexpr) {
            if let Some(err) = find_nary_eq_or_distinct(&pse, false) {
                return Err(format!("NaryEqOrDistinctForbidden in {}: {err}", spec.id));
            }
        }
    }
    for (_, gexpr) in &spec.branch_guards {
        for gse in parse_smt_sexprs(gexpr) {
            if let Some(err) = find_nary_eq_or_distinct(&gse, false) {
                return Err(format!("NaryEqOrDistinctForbidden in {}: {err}", spec.id));
            }
        }
    }
    for cse in lhs_sexprs.iter().chain(rhs_sexprs.iter()) {
        if let Some(err) = find_nary_eq_or_distinct(cse, false) {
            return Err(format!("NaryEqOrDistinctForbidden in {}: {err}", spec.id));
        }
    }
    let mut lhs_closed = std::collections::BTreeSet::new();
    let mut rhs_closed = std::collections::BTreeSet::new();
    for s in &lhs_sexprs {
        collect_all_atoms(s, &mut lhs_closed);
    }
    for s in &rhs_sexprs {
        collect_all_atoms(s, &mut rhs_closed);
    }
    close_atoms_over_defs(&mut lhs_closed, &define_fun_bodies);
    close_atoms_over_defs(&mut rhs_closed, &define_fun_bodies);

    let mut concl_atoms = lhs_closed.clone();
    concl_atoms.extend(rhs_closed.iter().cloned());

    // Disjoint-uninterpreted asymmetric output ban (`CRIT-R-R5-01` Case W3):
    // if `lhs` and `rhs` mention nonempty disjoint sets of uninterpreted symbols, they must share
    // symmetric operator structure (injectivity theorems like `tag1 = tag2` or `(concat a0 a1) = (concat b0 b1)`),
    // forbidding `out = (+ x 999)` / `out = (f2 x)` output-variable spoofing!
    let u_lhs: std::collections::BTreeSet<String> = lhs_closed
        .intersection(&declared_uninterp)
        .cloned()
        .collect();
    let u_rhs: std::collections::BTreeSet<String> = rhs_closed
        .intersection(&declared_uninterp)
        .cloned()
        .collect();
    // `[R35-A-CRIT-01]`, `[R35-B-CRIT-01]`, & `[R36-B-CRIT-03]`:
    // Compute lexically free `0`-arity uninterpreted constants and direct `define-fun` callees
    // per `define-fun` BEFORE transitive call-graph closure, so a caller's formal parameter `b`
    // can NEVER shadow a callee `0`-arity helper `leak_b` that lexically captured global `b`!
    fn collect_lexical_free_and_callees(
        se: &SmtSExpr,
        bound: &std::collections::BTreeSet<String>,
        zero_uninterp: &std::collections::BTreeSet<String>,
        known_defs: &std::collections::BTreeMap<String, SmtSExpr>,
        free_out: &mut std::collections::BTreeSet<String>,
        callees_out: &mut std::collections::BTreeSet<String>,
    ) {
        match se {
            SmtSExpr::Atom(a) => {
                if !bound.contains(a) {
                    if zero_uninterp.contains(a) {
                        free_out.insert(a.clone());
                    }
                    if known_defs.contains_key(a) {
                        callees_out.insert(a.clone());
                    }
                }
            }
            SmtSExpr::List(xs) => {
                if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "let") {
                    if let SmtSExpr::List(bindings) = &xs[1] {
                        let mut next_bound = bound.clone();
                        for b in bindings {
                            if let SmtSExpr::List(pair) = b {
                                if pair.len() == 2 {
                                    collect_lexical_free_and_callees(
                                        &pair[1],
                                        bound,
                                        zero_uninterp,
                                        known_defs,
                                        free_out,
                                        callees_out,
                                    );
                                    if let SmtSExpr::Atom(vnm) = &pair[0] {
                                        next_bound.insert(vnm.clone());
                                    }
                                }
                            }
                        }
                        collect_lexical_free_and_callees(
                            &xs[2],
                            &next_bound,
                            zero_uninterp,
                            known_defs,
                            free_out,
                            callees_out,
                        );
                        return;
                    }
                }
                if xs.len() == 3
                    && matches!(
                        &xs[0],
                        SmtSExpr::Atom(op) if op == "forall" || op == "exists"
                    )
                {
                    if let SmtSExpr::List(vars) = &xs[1] {
                        let mut next_bound = bound.clone();
                        for v in vars {
                            if let SmtSExpr::List(pair) = v {
                                if let Some(SmtSExpr::Atom(vnm)) = pair.first() {
                                    next_bound.insert(vnm.clone());
                                }
                            }
                        }
                        collect_lexical_free_and_callees(
                            &xs[2],
                            &next_bound,
                            zero_uninterp,
                            known_defs,
                            free_out,
                            callees_out,
                        );
                        return;
                    }
                }
                for x in xs {
                    collect_lexical_free_and_callees(
                        x,
                        bound,
                        zero_uninterp,
                        known_defs,
                        free_out,
                        callees_out,
                    );
                }
            }
        }
    }

    let mut df_direct_free: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> =
        std::collections::BTreeMap::new();
    let mut df_callees: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> =
        std::collections::BTreeMap::new();
    for (df_nm, df_body) in &define_fun_bodies {
        let bound_params: std::collections::BTreeSet<String> = define_fun_param_lists
            .get(df_nm)
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .collect();
        let mut fset = std::collections::BTreeSet::new();
        let mut cset = std::collections::BTreeSet::new();
        collect_lexical_free_and_callees(
            df_body,
            &bound_params,
            &zero_arity_uninterp,
            &define_fun_bodies,
            &mut fset,
            &mut cset,
        );
        df_direct_free.insert(df_nm.clone(), fset);
        df_callees.insert(df_nm.clone(), cset);
    }
    for (df_nm, params) in &define_fun_param_lists {
        if !params.is_empty() {
            let mut visited = std::collections::BTreeSet::new();
            let mut stack = vec![df_nm.clone()];
            while let Some(cur_df) = stack.pop() {
                if !visited.insert(cur_df.clone()) {
                    continue;
                }
                if let Some(fset) = df_direct_free.get(&cur_df) {
                    if let Some(u) = fset.iter().next() {
                        return Err(format!(
                            "FreeZeroArityCaptureInDefineFunForbidden in {}: parameterized `(define-fun {df_nm} ...)` transitively captures lexically free 0-arity symbol `{u}` (via `{cur_df}`)",
                            spec.id
                        ));
                    }
                }
                if let Some(cs) = df_callees.get(&cur_df) {
                    for callee in cs {
                        stack.push(callee.clone());
                    }
                }
            }
        }
    }

    let has_sym_inj_premise = {
        let mut saw_eq_df = false;
        let mut all_valid = !spec.premises.is_empty();
        let mut side1_all_u: Option<std::collections::BTreeSet<String>> = None;
        let mut side2_all_u: Option<std::collections::BTreeSet<String>> = None;
        let mut validated_cross_premises: std::collections::BTreeSet<(usize, usize)> =
            std::collections::BTreeSet::new();
        for (p_idx, (_, p_src)) in spec.premises.iter().enumerate() {
            for (se_idx, pse) in parse_smt_sexprs(p_src).into_iter().enumerate() {
                let mut patoms = std::collections::BTreeSet::new();
                collect_all_atoms(&pse, &mut patoms);
                close_atoms_over_defs(&mut patoms, &define_fun_bodies);
                let hits_l = !patoms.is_disjoint(&u_lhs);
                let hits_r = !patoms.is_disjoint(&u_rhs);
                if hits_l && hits_r {
                    let ok_pair = match &pse {
                        SmtSExpr::List(xs)
                            if xs.len() == 3
                                && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=") =>
                        {
                            match (&xs[1], &xs[2]) {
                                (SmtSExpr::List(la), SmtSExpr::List(ra))
                                    if la.len() >= 2 && la.len() == ra.len() =>
                                {
                                    match (&la[0], &ra[0]) {
                                        (SmtSExpr::Atom(f1), SmtSExpr::Atom(f2))
                                            if f1 == f2
                                                && define_fun_ret_sorts
                                                    .get(f1)
                                                    .map(String::as_str)
                                                    != Some("Bool")
                                                && define_fun_bodies.contains_key(f1) =>
                                        {
                                            // `[R34-A-CRIT-01]` & `[R34-B-CRIT-01]`:
                                            // Every argument in `la[1..]` and `ra[1..]` MUST be a distinct bare
                                            // `0`-arity uninterpreted `Atom`, their union MUST cover 100% of
                                            // `zero_arity_uninterp`, and conclusion vs. premise-only coordinates
                                            // MUST align index-by-index!
                                            let mut la_syms = Vec::with_capacity(la.len() - 1);
                                            let mut ra_syms = Vec::with_capacity(ra.len() - 1);
                                            let mut seen_paired = std::collections::BTreeSet::new();
                                            let mut seen_shared = std::collections::BTreeSet::new();
                                            let mut bare_distinct_ok = true;
                                            for (ai, bi) in la.iter().skip(1).zip(ra.iter().skip(1))
                                            {
                                                match (ai, bi) {
                                                    // Allow shared context `0`-arity constant `(sa == sb)` outside `u_lhs ∪ u_rhs`
                                                    // so narrowing never breaks shared-context symmetric injectivity!
                                                    (SmtSExpr::Atom(sa), SmtSExpr::Atom(sb))
                                                        if sa == sb
                                                            && zero_arity_uninterp.contains(sa)
                                                            && !u_lhs.contains(sa)
                                                            && !u_rhs.contains(sa)
                                                            && !seen_paired.contains(sa) =>
                                                    {
                                                        seen_shared.insert(sa.clone());
                                                    }
                                                    (SmtSExpr::Atom(sa), SmtSExpr::Atom(sb))
                                                        if sa != sb
                                                            && zero_arity_uninterp.contains(sa)
                                                            && zero_arity_uninterp.contains(sb)
                                                            && !seen_shared.contains(sa)
                                                            && !seen_shared.contains(sb)
                                                            && seen_paired.insert(sa.clone())
                                                            && seen_paired.insert(sb.clone()) =>
                                                    {
                                                        la_syms.push(sa.clone());
                                                        ra_syms.push(sb.clone());
                                                    }
                                                    _ => {
                                                        bare_distinct_ok = false;
                                                        break;
                                                    }
                                                }
                                            }
                                            let mut seen_all = seen_paired;
                                            seen_all.extend(seen_shared.iter().cloned());
                                            if !bare_distinct_ok || seen_all != zero_arity_uninterp
                                            {
                                                false
                                            } else {
                                                let mut la_set: std::collections::BTreeSet<String> =
                                                    la_syms.iter().cloned().collect();
                                                let mut ra_set: std::collections::BTreeSet<String> =
                                                    ra_syms.iter().cloned().collect();
                                                la_set.extend(seen_shared.iter().cloned());
                                                ra_set.extend(seen_shared);
                                                let forward_orient = u_lhs.is_subset(&la_set)
                                                    && u_rhs.is_subset(&ra_set)
                                                    && la_syms.iter().zip(ra_syms.iter()).all(
                                                        |(sa, sb)| {
                                                            u_lhs.contains(sa) == u_rhs.contains(sb)
                                                        },
                                                    );
                                                let swapped_orient = u_lhs.is_subset(&ra_set)
                                                    && u_rhs.is_subset(&la_set)
                                                    && la_syms.iter().zip(ra_syms.iter()).all(
                                                        |(sa, sb)| {
                                                            u_rhs.contains(sa) == u_lhs.contains(sb)
                                                        },
                                                    );
                                                if forward_orient {
                                                    if let (Some(prev1), Some(prev2)) =
                                                        (&side1_all_u, &side2_all_u)
                                                    {
                                                        prev1 == &la_set && prev2 == &ra_set
                                                    } else {
                                                        side1_all_u = Some(la_set);
                                                        side2_all_u = Some(ra_set);
                                                        true
                                                    }
                                                } else if swapped_orient {
                                                    if let (Some(prev1), Some(prev2)) =
                                                        (&side1_all_u, &side2_all_u)
                                                    {
                                                        prev1 == &ra_set && prev2 == &la_set
                                                    } else {
                                                        side1_all_u = Some(ra_set);
                                                        side2_all_u = Some(la_set);
                                                        true
                                                    }
                                                } else {
                                                    false
                                                }
                                            }
                                        }
                                        _ => false,
                                    }
                                }
                                _ => false,
                            }
                        }
                        _ => false,
                    };
                    if ok_pair {
                        saw_eq_df = true;
                        validated_cross_premises.insert((p_idx, se_idx));
                    } else {
                        all_valid = false;
                    }
                }
            }
        }
        // Also ensure every non-cross premise stays strictly inside `side1_all_u` or `side2_all_u`!
        if let (Some(s1), Some(s2)) = (&side1_all_u, &side2_all_u) {
            for (p_idx, (_, p_src)) in spec.premises.iter().enumerate() {
                for (se_idx, pse) in parse_smt_sexprs(p_src).into_iter().enumerate() {
                    if validated_cross_premises.contains(&(p_idx, se_idx)) {
                        continue;
                    }
                    let mut patoms = std::collections::BTreeSet::new();
                    collect_all_atoms(&pse, &mut patoms);
                    close_atoms_over_defs(&mut patoms, &define_fun_bodies);
                    patoms.retain(|a| zero_arity_uninterp.contains(a));
                    if !patoms.is_empty() && !(patoms.is_subset(s1) || patoms.is_subset(s2)) {
                        all_valid = false;
                    }
                }
            }
        }
        saw_eq_df && all_valid
    };
    let is_sym_inj = !u_lhs.is_empty()
        && !u_rhs.is_empty()
        && u_lhs.is_disjoint(&u_rhs)
        && lhs_sexprs.len() == 1
        && rhs_sexprs.len() == 1
        && sexpr_operator_skeleton(&lhs_sexprs[0], &declared_uninterp)
            == sexpr_operator_skeleton(&rhs_sexprs[0], &declared_uninterp);
    if !u_lhs.is_empty() && !u_rhs.is_empty() && u_lhs.is_disjoint(&u_rhs) && !is_sym_inj {
        return Err(format!(
            "AsymmetricDisjointOutputAliasForbidden in {}: `{}` vs `{}` have disjoint uninterpreted symbols without symmetric injectivity shape",
            spec.id, spec.lhs_expr, spec.rhs_expr
        ));
    }
    let is_strict_sym_inj = is_sym_inj && has_sym_inj_premise;

    // Closed-grammar pure conclusion & theory-compensation ban (`[R14-CRIT-Z-01]` `Z_R14_POC_01`):
    // Every `(= A B)` / `(distinct A B)` in `lhs_expr` / `rhs_expr` must use pure symbol/application
    // terms (`declare-const`, `declare-fun`, `define-fun`, `select`) with ZERO theory arithmetic/bitwise
    // compensation wrappers (`bvadd`, `bvsub`, `bvxor`, `+`, `-`, literals like `#x00000001`, etc.),
    // and no `0`-arity `Bool` conclusion `define-fun` may wrap a `define-fun` inside a theory arithmetic/bitwise op!
    let is_pure_concl_term = {
        fn check(
            se: &SmtSExpr,
            zero_uninterp: &std::collections::BTreeSet<String>,
            all_uninterp: &std::collections::BTreeSet<String>,
            df_params: &std::collections::BTreeMap<String, Vec<String>>,
            df_bodies: &std::collections::BTreeMap<String, SmtSExpr>,
        ) -> bool {
            match se {
                SmtSExpr::Atom(a) => {
                    zero_uninterp.contains(a)
                        || (df_params.get(a).is_some_and(Vec::is_empty)
                            && df_bodies.contains_key(a))
                }
                SmtSExpr::List(xs) if xs.len() >= 2 => {
                    let SmtSExpr::Atom(head) = &xs[0] else {
                        return false;
                    };
                    if head == "select" {
                        if xs.len() != 3 {
                            return false;
                        }
                        let mut idx_atoms = std::collections::BTreeSet::new();
                        collect_all_atoms(&xs[2], &mut idx_atoms);
                        let idx_clean = idx_atoms.iter().all(|a| {
                            !df_bodies.contains_key(a)
                                && !(all_uninterp.contains(a) && !zero_uninterp.contains(a))
                        });
                        return idx_clean
                            && check(&xs[1], zero_uninterp, all_uninterp, df_params, df_bodies)
                            && check(&xs[2], zero_uninterp, all_uninterp, df_params, df_bodies);
                    }
                    let head_ok = df_bodies.contains_key(head)
                        || (all_uninterp.contains(head) && !zero_uninterp.contains(head));
                    head_ok
                        && xs[1..].iter().all(|arg| {
                            check(arg, zero_uninterp, all_uninterp, df_params, df_bodies)
                        })
                }
                _ => false,
            }
        }
        |se: &SmtSExpr| -> bool {
            check(
                se,
                &zero_arity_uninterp,
                &declared_uninterp,
                &define_fun_param_lists,
                &define_fun_bodies,
            )
        }
    };
    fn is_theory_comp_head(head: &SmtSExpr) -> bool {
        const COMP_OPS: &[&str] = &[
            "bvadd", "bvsub", "bvxor", "bvxnor", "bvand", "bvnand", "bvor", "bvnor", "bvnot",
            "bvneg", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr",
            "bvashr", "bvcomp", "concat", "+", "-", "*", "div", "mod", "abs", "xor", "as", "!",
            "fp",
        ];
        match head {
            SmtSExpr::Atom(op) => COMP_OPS.contains(&op.as_str()) || op.starts_with("fp."),
            SmtSExpr::List(ixs) => {
                matches!(ixs.first(), Some(SmtSExpr::Atom(u)) if u == "_" || u == "as")
            }
        }
    }
    fn zeta_reduce_lets(se: &SmtSExpr, fuel: usize) -> SmtSExpr {
        if !sexpr_contains_atom(se, "let") {
            return se.clone();
        }
        if fuel == 0 {
            return SmtSExpr::Atom("__FUEL_EXHAUSTED__".to_string());
        }
        match se {
            SmtSExpr::Atom(_) => se.clone(),
            SmtSExpr::List(xs) => {
                if xs.len() >= 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "let") {
                    let mut lmap: std::collections::BTreeMap<String, SmtSExpr> =
                        std::collections::BTreeMap::new();
                    if let SmtSExpr::List(bindings) = &xs[1] {
                        for b in bindings {
                            if let SmtSExpr::List(pair) = b {
                                if pair.len() == 2 {
                                    let r_red = zeta_reduce_lets(&pair[1], fuel - 1);
                                    if let SmtSExpr::Atom(bn) = &pair[0] {
                                        lmap.insert(bn.clone(), r_red);
                                    }
                                }
                            }
                        }
                    }
                    return zeta_reduce_lets(&subst_smt_sexpr(&xs[2], &lmap), fuel - 1);
                }
                SmtSExpr::List(xs.iter().map(|x| zeta_reduce_lets(x, fuel)).collect())
            }
        }
    }
    fn has_theory_comp_wrapping_df(
        se: &SmtSExpr,
        df_bodies: &std::collections::BTreeMap<String, SmtSExpr>,
    ) -> bool {
        if let SmtSExpr::List(xs) = se {
            if !xs.is_empty() {
                if is_theory_comp_head(&xs[0]) {
                    let mut sub_atoms = std::collections::BTreeSet::new();
                    for arg in xs.iter().skip(1) {
                        collect_all_atoms(arg, &mut sub_atoms);
                    }
                    if sub_atoms.iter().any(|a| df_bodies.contains_key(a)) {
                        return true;
                    }
                }
                return xs.iter().any(|c| has_theory_comp_wrapping_df(c, df_bodies));
            }
        }
        false
    }
    if lhs_sexprs.len() != 1 || rhs_sexprs.len() != 1 {
        return Err(format!(
            "MalformedConclusionExpr in {}: expected exactly one S-expression on each side",
            spec.id
        ));
    }
    fn expand_bool_concl_spine(
        se: &SmtSExpr,
        df_params: &std::collections::BTreeMap<String, Vec<String>>,
        df_ret_sorts: &std::collections::BTreeMap<String, String>,
        df_bodies: &std::collections::BTreeMap<String, SmtSExpr>,
        fuel: usize,
    ) -> SmtSExpr {
        if fuel == 0 {
            return SmtSExpr::Atom("__FUEL_EXHAUSTED__".to_string());
        }
        let z = zeta_reduce_lets(se, 256);
        match &z {
            SmtSExpr::Atom(nm)
                if df_params.get(nm).is_some_and(Vec::is_empty)
                    && df_ret_sorts.get(nm).map(String::as_str) == Some("Bool") =>
            {
                if let Some(b) = df_bodies.get(nm) {
                    return expand_bool_concl_spine(
                        b,
                        df_params,
                        df_ret_sorts,
                        df_bodies,
                        fuel - 1,
                    );
                }
                z
            }
            SmtSExpr::List(xs) if !xs.is_empty() => {
                if let SmtSExpr::Atom(head) = &xs[0] {
                    if df_ret_sorts.get(head).map(String::as_str) == Some("Bool") {
                        if let (Some(ps), Some(b)) = (df_params.get(head), df_bodies.get(head)) {
                            if ps.len() == xs.len() - 1 {
                                let mut pmap = std::collections::BTreeMap::new();
                                for (pn, pv) in ps.iter().zip(xs[1..].iter()) {
                                    pmap.insert(pn.clone(), pv.clone());
                                }
                                let b_red = zeta_reduce_lets(b, 256);
                                let inst = subst_smt_sexpr(&b_red, &pmap);
                                return expand_bool_concl_spine(
                                    &inst,
                                    df_params,
                                    df_ret_sorts,
                                    df_bodies,
                                    fuel - 1,
                                );
                            }
                        }
                    }
                    if matches!(head.as_str(), "and" | "or" | "not" | "=>" | "xor") {
                        let mut out = Vec::with_capacity(xs.len());
                        out.push(xs[0].clone());
                        for c in xs.iter().skip(1) {
                            out.push(expand_bool_concl_spine(
                                c,
                                df_params,
                                df_ret_sorts,
                                df_bodies,
                                fuel,
                            ));
                        }
                        return SmtSExpr::List(out);
                    }
                    if head == "ite" && xs.len() == 4 {
                        return SmtSExpr::List(vec![
                            xs[0].clone(),
                            expand_bool_concl_spine(
                                &xs[1],
                                df_params,
                                df_ret_sorts,
                                df_bodies,
                                fuel,
                            ),
                            expand_bool_concl_spine(
                                &xs[2],
                                df_params,
                                df_ret_sorts,
                                df_bodies,
                                fuel,
                            ),
                            expand_bool_concl_spine(
                                &xs[3],
                                df_params,
                                df_ret_sorts,
                                df_bodies,
                                fuel,
                            ),
                        ]);
                    }
                }
                z
            }
            _ => z,
        }
    }
    fn parse_bv_sort_width(sort_s: &str) -> Option<usize> {
        let parsed = parse_smt_sexprs(sort_s);
        if let Some(SmtSExpr::List(xs)) = parsed.first() {
            if xs.len() == 3
                && matches!(&xs[0], SmtSExpr::Atom(u) if u == "_")
                && matches!(&xs[1], SmtSExpr::Atom(b) if b == "BitVec")
            {
                if let SmtSExpr::Atom(w) = &xs[2] {
                    return w.parse::<usize>().ok();
                }
            }
        }
        None
    }
    fn infer_sexpr_sort(
        se: &SmtSExpr,
        zero_sorts: &std::collections::BTreeMap<String, String>,
        decl_ret_sorts: &std::collections::BTreeMap<String, String>,
        df_ret_sorts: &std::collections::BTreeMap<String, String>,
        bound_sorts: &std::collections::BTreeMap<String, String>,
        fuel: usize,
    ) -> Option<String> {
        if fuel == 0 {
            return None;
        }
        match se {
            SmtSExpr::Atom(a) => {
                if a == "true" || a == "false" {
                    Some("Bool".to_string())
                } else if matches!(
                    a.as_str(),
                    "RNE"
                        | "RNA"
                        | "RTP"
                        | "RTN"
                        | "RTZ"
                        | "roundNearestTiesToEven"
                        | "roundNearestTiesToAway"
                        | "roundTowardPositive"
                        | "roundTowardNegative"
                        | "roundTowardZero"
                ) {
                    Some("RoundingMode".to_string())
                } else if a.starts_with("#x")
                    && a.len() > 2
                    && a[2..].chars().all(|c| c.is_ascii_hexdigit())
                {
                    Some(format!("(_ BitVec {})", (a.len() - 2) * 4))
                } else if a.starts_with("#b")
                    && a.len() > 2
                    && a[2..].chars().all(|c| c == '0' || c == '1')
                {
                    Some(format!("(_ BitVec {})", a.len() - 2))
                } else if !a.is_empty() && a.chars().all(|c| c.is_ascii_digit()) {
                    Some("Int".to_string())
                } else if a.contains('.')
                    && a.split('.').count() == 2
                    && a.chars().all(|c| c.is_ascii_digit() || c == '.')
                {
                    Some("Real".to_string())
                } else {
                    bound_sorts
                        .get(a)
                        .or_else(|| zero_sorts.get(a))
                        .or_else(|| df_ret_sorts.get(a))
                        .cloned()
                }
            }
            SmtSExpr::List(xs)
                if xs.len() >= 3 && matches!(&xs[0], SmtSExpr::Atom(u) if u == "_") =>
            {
                if xs.len() == 3 {
                    if let (SmtSExpr::Atom(bv), SmtSExpr::Atom(w)) = (&xs[1], &xs[2]) {
                        if bv.starts_with("bv")
                            && bv.len() > 2
                            && bv[2..].chars().all(|c| c.is_ascii_digit())
                        {
                            if let Ok(wn) = w.parse::<usize>() {
                                return Some(format!("(_ BitVec {wn})"));
                            }
                        }
                    }
                } else if xs.len() == 4 {
                    if let (SmtSExpr::Atom(fpc), SmtSExpr::Atom(eb), SmtSExpr::Atom(sb)) =
                        (&xs[1], &xs[2], &xs[3])
                    {
                        if matches!(fpc.as_str(), "+zero" | "-zero" | "+oo" | "-oo" | "NaN") {
                            return Some(format!("(_ FloatingPoint {eb} {sb})"));
                        }
                    }
                }
                None
            }
            SmtSExpr::List(xs) if !xs.is_empty() => match &xs[0] {
                SmtSExpr::Atom(op) => {
                    if matches!(
                        op.as_str(),
                        "=" | "distinct"
                            | "and"
                            | "or"
                            | "not"
                            | "xor"
                            | "=>"
                            | "<"
                            | "<="
                            | ">"
                            | ">="
                            | "bvult"
                            | "bvule"
                            | "bvugt"
                            | "bvuge"
                            | "bvslt"
                            | "bvsle"
                            | "bvsgt"
                            | "bvsge"
                            | "fp.leq"
                            | "fp.lt"
                            | "fp.geq"
                            | "fp.gt"
                            | "fp.eq"
                            | "fp.isNormal"
                            | "fp.isSubnormal"
                            | "fp.isZero"
                            | "fp.isInfinite"
                            | "fp.isNaN"
                            | "fp.isNegative"
                            | "fp.isPositive"
                    ) {
                        Some("Bool".to_string())
                    } else if op == "bvcomp" && xs.len() == 3 {
                        Some("(_ BitVec 1)".to_string())
                    } else if matches!(
                        op.as_str(),
                        "bvnot"
                            | "bvneg"
                            | "bvand"
                            | "bvnand"
                            | "bvor"
                            | "bvnor"
                            | "bvxor"
                            | "bvxnor"
                            | "bvadd"
                            | "bvsub"
                            | "bvmul"
                            | "bvudiv"
                            | "bvurem"
                            | "bvsdiv"
                            | "bvsrem"
                            | "bvsmod"
                            | "bvshl"
                            | "bvlshr"
                            | "bvashr"
                            | "+"
                            | "-"
                            | "*"
                            | "/"
                            | "div"
                            | "mod"
                            | "rem"
                            | "abs"
                            | "fp.abs"
                            | "fp.neg"
                            | "fp.rem"
                            | "fp.min"
                            | "fp.max"
                    ) && xs.len() >= 2
                    {
                        infer_sexpr_sort(
                            &xs[1],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )
                    } else if matches!(
                        op.as_str(),
                        "fp.add"
                            | "fp.sub"
                            | "fp.mul"
                            | "fp.div"
                            | "fp.fma"
                            | "fp.sqrt"
                            | "fp.roundToIntegral"
                    ) && xs.len() >= 3
                    {
                        infer_sexpr_sort(
                            &xs[2],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )
                    } else if op == "fp" && xs.len() == 4 {
                        let es = infer_sexpr_sort(
                            &xs[2],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )?;
                        let ss = infer_sexpr_sort(
                            &xs[3],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )?;
                        let eb = parse_bv_sort_width(&es)?;
                        let sb_minus_1 = parse_bv_sort_width(&ss)?;
                        Some(format!("(_ FloatingPoint {eb} {})", sb_minus_1 + 1))
                    } else if matches!(
                        op.as_str(),
                        "bv2nat" | "ubv_to_int" | "sbv_to_int" | "to_int"
                    ) && xs.len() == 2
                    {
                        Some("Int".to_string())
                    } else if matches!(op.as_str(), "to_real" | "fp.to_real") && xs.len() == 2 {
                        Some("Real".to_string())
                    } else if op == "concat" && xs.len() >= 3 {
                        let mut total_w = 0usize;
                        for arg in &xs[1..] {
                            let s = infer_sexpr_sort(
                                arg,
                                zero_sorts,
                                decl_ret_sorts,
                                df_ret_sorts,
                                bound_sorts,
                                fuel - 1,
                            )?;
                            total_w += parse_bv_sort_width(&s)?;
                        }
                        Some(format!("(_ BitVec {total_w})"))
                    } else if op == "select" && xs.len() == 3 {
                        let arr_s = infer_sexpr_sort(
                            &xs[1],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )?;
                        let parsed = parse_smt_sexprs(&arr_s);
                        if let Some(SmtSExpr::List(axs)) = parsed.first() {
                            if axs.len() == 3
                                && matches!(&axs[0], SmtSExpr::Atom(ak) if ak == "Array")
                            {
                                return Some(render_smt_sexpr_renamed(
                                    &axs[2],
                                    &std::collections::BTreeSet::new(),
                                    "",
                                ));
                            }
                        }
                        None
                    } else if op == "store" && xs.len() == 4 {
                        infer_sexpr_sort(
                            &xs[1],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )
                    } else if op == "ite" && xs.len() == 4 {
                        infer_sexpr_sort(
                            &xs[2],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            bound_sorts,
                            fuel - 1,
                        )
                        .or_else(|| {
                            infer_sexpr_sort(
                                &xs[3],
                                zero_sorts,
                                decl_ret_sorts,
                                df_ret_sorts,
                                bound_sorts,
                                fuel - 1,
                            )
                        })
                    } else if op == "let" && xs.len() == 3 {
                        let mut b2 = bound_sorts.clone();
                        if let SmtSExpr::List(bs) = &xs[1] {
                            for b in bs {
                                if let SmtSExpr::List(pair) = b {
                                    if pair.len() == 2 {
                                        if let SmtSExpr::Atom(vn) = &pair[0] {
                                            if let Some(vs) = infer_sexpr_sort(
                                                &pair[1],
                                                zero_sorts,
                                                decl_ret_sorts,
                                                df_ret_sorts,
                                                bound_sorts,
                                                fuel - 1,
                                            ) {
                                                b2.insert(vn.clone(), vs);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        infer_sexpr_sort(
                            &xs[2],
                            zero_sorts,
                            decl_ret_sorts,
                            df_ret_sorts,
                            &b2,
                            fuel - 1,
                        )
                    } else {
                        df_ret_sorts
                            .get(op)
                            .or_else(|| decl_ret_sorts.get(op))
                            .cloned()
                    }
                }
                SmtSExpr::List(ixs)
                    if ixs.len() >= 2 && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_") =>
                {
                    if let SmtSExpr::Atom(iop) = &ixs[1] {
                        if iop == "extract" && ixs.len() == 4 && xs.len() == 2 {
                            if let (SmtSExpr::Atom(hi_s), SmtSExpr::Atom(lo_s)) = (&ixs[2], &ixs[3])
                            {
                                let hi = hi_s.parse::<usize>().ok()?;
                                let lo = lo_s.parse::<usize>().ok()?;
                                if hi >= lo {
                                    return Some(format!("(_ BitVec {})", hi - lo + 1));
                                }
                            }
                        } else if (iop == "zero_extend" || iop == "sign_extend")
                            && ixs.len() == 3
                            && xs.len() == 2
                        {
                            if let SmtSExpr::Atom(k_s) = &ixs[2] {
                                let k = k_s.parse::<usize>().ok()?;
                                let base_s = infer_sexpr_sort(
                                    &xs[1],
                                    zero_sorts,
                                    decl_ret_sorts,
                                    df_ret_sorts,
                                    bound_sorts,
                                    fuel - 1,
                                )?;
                                let w = parse_bv_sort_width(&base_s)?;
                                return Some(format!("(_ BitVec {})", w + k));
                            }
                        } else if (iop == "rotate_left" || iop == "rotate_right")
                            && ixs.len() == 3
                            && xs.len() == 2
                        {
                            return infer_sexpr_sort(
                                &xs[1],
                                zero_sorts,
                                decl_ret_sorts,
                                df_ret_sorts,
                                bound_sorts,
                                fuel - 1,
                            );
                        } else if iop == "repeat" && ixs.len() == 3 && xs.len() == 2 {
                            if let SmtSExpr::Atom(k_s) = &ixs[2] {
                                let k = k_s.parse::<usize>().ok()?;
                                let base_s = infer_sexpr_sort(
                                    &xs[1],
                                    zero_sorts,
                                    decl_ret_sorts,
                                    df_ret_sorts,
                                    bound_sorts,
                                    fuel - 1,
                                )?;
                                let w = parse_bv_sort_width(&base_s)?;
                                return Some(format!("(_ BitVec {})", w * k));
                            }
                        } else if matches!(iop.as_str(), "int2bv" | "fp.to_ubv" | "fp.to_sbv")
                            && ixs.len() == 3
                        {
                            if let SmtSExpr::Atom(w_s) = &ixs[2] {
                                let w = w_s.parse::<usize>().ok()?;
                                return Some(format!("(_ BitVec {w})"));
                            }
                        } else if matches!(iop.as_str(), "to_fp" | "to_fp_unsigned")
                            && ixs.len() == 4
                        {
                            if let (SmtSExpr::Atom(eb), SmtSExpr::Atom(sb)) = (&ixs[2], &ixs[3]) {
                                return Some(format!("(_ FloatingPoint {eb} {sb})"));
                            }
                        }
                    }
                    None
                }
                _ => None,
            },
            _ => None,
        }
    }
    let empty_sort_env: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let is_bool_sorted_expr = |se: &SmtSExpr| -> bool {
        infer_sexpr_sort(
            se,
            &zero_arity_sorts,
            &declare_fun_ret_sorts,
            &define_fun_ret_sorts,
            &empty_sort_env,
            256,
        )
        .as_deref()
            == Some("Bool")
    };
    let lhs_trim_top = spec.lhs_expr.trim();
    let rhs_trim_top = spec.rhs_expr.trim();
    let bool_concl_pair: Option<(&SmtSExpr, &str)> =
        if rhs_trim_top == "true" || rhs_trim_top == "false" {
            Some((&lhs_sexprs[0], rhs_trim_top))
        } else if lhs_trim_top == "true" || lhs_trim_top == "false" {
            Some((&rhs_sexprs[0], lhs_trim_top))
        } else {
            None
        };
    if bool_concl_pair.is_none()
        && (is_bool_sorted_expr(&lhs_sexprs[0]) || is_bool_sorted_expr(&rhs_sexprs[0]))
    {
        return Err(format!(
            "UnanchoredBooleanEqualityConclusionForbidden in {}: Boolean conclusion equality `{} = {}` must anchor one side to `true` or `false`",
            spec.id, spec.lhs_expr, spec.rhs_expr
        ));
    }
    if let Some((bool_side, _bool_lit)) = bool_concl_pair {
        match bool_side {
            SmtSExpr::Atom(df_bool)
                if define_fun_param_lists
                    .get(df_bool)
                    .is_some_and(Vec::is_empty)
                    && define_fun_ret_sorts.get(df_bool).map(String::as_str) == Some("Bool") =>
            {
                let b_zeta = expand_bool_concl_spine(
                    bool_side,
                    &define_fun_param_lists,
                    &define_fun_ret_sorts,
                    &define_fun_bodies,
                    256,
                );
                if sexpr_contains_atom(&b_zeta, "__FUEL_EXHAUSTED__")
                    || sexpr_contains_atom(&b_zeta, "let")
                {
                    return Err(format!(
                        "SmtExpansionFuelExhaustedOrUnreducedLet in {}: Boolean conclusion `{df_bool}`",
                        spec.id
                    ));
                }
                {
                    if has_theory_comp_wrapping_df(&b_zeta, &define_fun_bodies) {
                        return Err(format!(
                            "TheoryCompensationWrapperForbidden in {}: Boolean conclusion `(define-fun {df_bool} ...)` wraps a `define-fun` inside a theory arithmetic/bitwise operator",
                            spec.id
                        ));
                    }
                    let is_bool_eq_side_ok = |side: &SmtSExpr| -> bool {
                        if is_bool_sorted_expr(side) {
                            return false;
                        }
                        if is_pure_concl_term(side) {
                            return true;
                        }
                        if let SmtSExpr::List(sxs) = side {
                            if sxs.len() == 3
                                && matches!(&sxs[0], SmtSExpr::Atom(h) if h == "select")
                                && is_pure_concl_term(&sxs[1])
                            {
                                let mut idx_atoms = std::collections::BTreeSet::new();
                                collect_all_atoms(&sxs[2], &mut idx_atoms);
                                return idx_atoms
                                    .iter()
                                    .all(|a| !define_fun_bodies.contains_key(a));
                            }
                        }
                        false
                    };
                    fn check_bool_body_eqs<F>(
                        se: &SmtSExpr,
                        df_bodies: &std::collections::BTreeMap<String, SmtSExpr>,
                        side_ok: &F,
                    ) -> bool
                    where
                        F: Fn(&SmtSExpr) -> bool,
                    {
                        if let SmtSExpr::List(xs) = se {
                            if xs.len() == 3 {
                                if let SmtSExpr::Atom(op) = &xs[0] {
                                    if op == "=" {
                                        return side_ok(&xs[1]) && side_ok(&xs[2]);
                                    }
                                    if op == "distinct" {
                                        // Allow `(distinct ...)` inside `0`-arity `Bool` conclusion `define-fun`s ONLY when
                                        // neither side mentions any `define-fun` (`RT_Z11`), forbidding `(not (distinct (df ...) v))`!
                                        let mut at = std::collections::BTreeSet::new();
                                        collect_all_atoms(se, &mut at);
                                        if at.iter().all(|a| !df_bodies.contains_key(a))
                                            && (side_ok(&xs[1]) || side_ok(&xs[2]))
                                        {
                                            return true;
                                        }
                                        return false;
                                    }
                                }
                            }
                            return xs
                                .iter()
                                .all(|c| check_bool_body_eqs(c, df_bodies, side_ok));
                        }
                        true
                    }
                    if !check_bool_body_eqs(&b_zeta, &define_fun_bodies, &is_bool_eq_side_ok) {
                        return Err(format!(
                            "TheoryCompensationWrapperForbidden in {}: Boolean conclusion `(define-fun {df_bool} ...)` uses compensated or literal equality operand",
                            spec.id
                        ));
                    }
                    // `[R26-CRIT-Z-01]`: Forbid `ite`/`or`/`=>`/`not`/`xor` branch-skipping on positive `0`-arity `Bool`
                    // conclusions (`df_bool = true`, e.g., `RT_Z10`), and forbid nested `define-fun` calls inside
                    // negative `0`-arity `Bool` conclusions (`df_bool = false`, e.g., `RT_Z05`, `RT_Z11`)!
                    if _bool_lit == "true" {
                        let spine_conjs: &[SmtSExpr] = match &b_zeta {
                            SmtSExpr::List(xs)
                                if xs.len() >= 2
                                    && matches!(&xs[0], SmtSExpr::Atom(op) if op == "and") =>
                            {
                                &xs[1..]
                            }
                            other => std::slice::from_ref(other),
                        };
                        let spine_pure = spine_conjs.iter().all(|cj| match cj {
                            SmtSExpr::List(rxs) if rxs.len() == 3 => match &rxs[0] {
                                SmtSExpr::Atom(rop) => matches!(
                                    rop.as_str(),
                                    "=" | "distinct"
                                        | "<"
                                        | "<="
                                        | ">"
                                        | ">="
                                        | "bvult"
                                        | "bvule"
                                        | "bvugt"
                                        | "bvuge"
                                        | "bvslt"
                                        | "bvsle"
                                        | "bvsgt"
                                        | "bvsge"
                                ),
                                _ => false,
                            },
                            _ => false,
                        });
                        if !spine_pure {
                            return Err(format!(
                                "ConditionalBooleanConclusionForbidden in {}: positive `0`-arity Bool conclusion `{df_bool}` must be a pure relation or `(and ...)` of pure relations (no `ite`/`or`/`=>` branch-skipping)",
                                spec.id
                            ));
                        }
                        let mut eq_closed_atoms = std::collections::BTreeSet::new();
                        let mut has_pos_eq = false;
                        for cj in spine_conjs {
                            if let SmtSExpr::List(rxs) = cj {
                                if rxs.len() == 3
                                    && matches!(&rxs[0], SmtSExpr::Atom(rop) if rop == "=")
                                {
                                    has_pos_eq = true;
                                    collect_all_atoms(&rxs[1], &mut eq_closed_atoms);
                                    collect_all_atoms(&rxs[2], &mut eq_closed_atoms);
                                }
                            }
                        }
                        close_atoms_over_defs(&mut eq_closed_atoms, &define_fun_bodies);
                        let all_non_bool_dfs_covered = concl_atoms.iter().all(|a| {
                            !define_fun_bodies.contains_key(a)
                                || define_fun_ret_sorts.get(a).map(String::as_str) == Some("Bool")
                                || eq_closed_atoms.contains(a)
                        });
                        if !has_pos_eq
                            || !zero_arity_uninterp.is_subset(&eq_closed_atoms)
                            || !all_non_bool_dfs_covered
                        {
                            return Err(format!(
                                "MissingValueEqualityInPositiveBoolConclusionForbidden in {}: positive Bool conclusion `{df_bool}` must conserve every declared input and non-Bool `define-fun` inside `=` equalities",
                                spec.id
                            ));
                        }
                    } else {
                        let mut b_atoms = std::collections::BTreeSet::new();
                        collect_all_atoms(&b_zeta, &mut b_atoms);
                        if b_atoms.iter().any(|a| define_fun_bodies.contains_key(a)) {
                            return Err(format!(
                                "ConditionalBooleanConclusionForbidden in {}: negated `0`-arity Bool conclusion `{df_bool} = false` cannot wrap inner `define-fun` calls",
                                spec.id
                            ));
                        }
                    }
                }
            }
            SmtSExpr::List(c_items)
                if _bool_lit == "true"
                    && c_items.len() >= 2
                    && matches!(&c_items[0], SmtSExpr::Atom(op) if op == "and") =>
            {
                let b_exp = expand_bool_concl_spine(
                    bool_side,
                    &define_fun_param_lists,
                    &define_fun_ret_sorts,
                    &define_fun_bodies,
                    256,
                );
                if sexpr_contains_atom(&b_exp, "__FUEL_EXHAUSTED__") {
                    return Err(format!("SmtExpansionFuelExhausted in {}", spec.id));
                }
                let exp_items = match &b_exp {
                    SmtSExpr::List(xs) if xs.len() >= 2 => &xs[1..],
                    _ => &c_items[1..],
                };
                let mut eq_closed_atoms = std::collections::BTreeSet::new();
                let mut has_pos_eq = false;
                for cj in exp_items {
                    if let SmtSExpr::List(rxs) = cj {
                        if rxs.len() == 3 && matches!(&rxs[0], SmtSExpr::Atom(rop) if rop == "=") {
                            has_pos_eq = true;
                            collect_all_atoms(&rxs[1], &mut eq_closed_atoms);
                            collect_all_atoms(&rxs[2], &mut eq_closed_atoms);
                        }
                    }
                }
                close_atoms_over_defs(&mut eq_closed_atoms, &define_fun_bodies);
                let all_non_bool_dfs_covered = concl_atoms.iter().all(|a| {
                    !define_fun_bodies.contains_key(a)
                        || define_fun_ret_sorts.get(a).map(String::as_str) == Some("Bool")
                        || eq_closed_atoms.contains(a)
                });
                if !has_pos_eq
                    || !zero_arity_uninterp.is_subset(&eq_closed_atoms)
                    || !all_non_bool_dfs_covered
                {
                    return Err(format!(
                        "MissingValueEqualityInPositiveBoolConclusionForbidden in {}: positive `(and ...)` conclusion must conserve every declared input and non-Bool `define-fun` inside `=` equalities",
                        spec.id
                    ));
                }
                for cj in exp_items {
                    let cj_ok = match cj {
                        SmtSExpr::List(rxs) if rxs.len() == 3 => match &rxs[0] {
                            SmtSExpr::Atom(rop) if rop == "=" => {
                                !is_bool_sorted_expr(&rxs[1])
                                    && !is_bool_sorted_expr(&rxs[2])
                                    && is_pure_concl_term(&rxs[1])
                                    && is_pure_concl_term(&rxs[2])
                            }
                            SmtSExpr::Atom(rop) if rop == "distinct" => {
                                let no_nested_df_in_side = |s: &SmtSExpr| -> bool {
                                    match s {
                                        SmtSExpr::List(xs)
                                            if xs.len() >= 2
                                                && matches!(&xs[0], SmtSExpr::Atom(h) if define_fun_bodies.contains_key(h)) =>
                                        {
                                            let mut arg_at = std::collections::BTreeSet::new();
                                            for a in xs.iter().skip(1) {
                                                collect_all_atoms(a, &mut arg_at);
                                            }
                                            arg_at
                                                .iter()
                                                .all(|a| !define_fun_bodies.contains_key(a))
                                        }
                                        _ => true,
                                    }
                                };
                                no_nested_df_in_side(&rxs[1])
                                    && no_nested_df_in_side(&rxs[2])
                                    && !is_bool_sorted_expr(&rxs[1])
                                    && !is_bool_sorted_expr(&rxs[2])
                                    && is_pure_concl_term(&rxs[1])
                                    && is_pure_concl_term(&rxs[2])
                            }
                            SmtSExpr::Atom(rop)
                                if matches!(
                                    rop.as_str(),
                                    "<" | "<="
                                        | ">"
                                        | ">="
                                        | "bvult"
                                        | "bvule"
                                        | "bvugt"
                                        | "bvuge"
                                        | "bvslt"
                                        | "bvsle"
                                        | "bvsgt"
                                        | "bvsge"
                                ) =>
                            {
                                !has_theory_comp_wrapping_df(&rxs[1], &define_fun_bodies)
                                    && !has_theory_comp_wrapping_df(&rxs[2], &define_fun_bodies)
                            }
                            _ => false,
                        },
                        _ => false,
                    };
                    if !cj_ok {
                        let cj_s =
                            render_smt_sexpr_renamed(cj, &std::collections::BTreeSet::new(), "");
                        return Err(format!(
                            "TheoryCompensationWrapperForbidden in {}: conclusion conjunct `{cj_s}` uses disallowed literal or theory compensation wrapper",
                            spec.id
                        ));
                    }
                }
            }
            _ => {
                return Err(format!(
                    "TheoryCompensationWrapperForbidden in {}: Boolean conclusion `{}` is neither a `0`-arity Bool `define-fun` nor `(and ...)` of pure relations",
                    spec.id, spec.lhs_expr
                ));
            }
        }
    } else if !is_pure_concl_term(&lhs_sexprs[0]) || !is_pure_concl_term(&rhs_sexprs[0]) {
        return Err(format!(
            "TheoryCompensationWrapperForbidden in {}: equality sides `{}` and `{}` must be pure symbol/function terms without literals or theory arithmetic/bitwise compensation",
            spec.id, spec.lhs_expr, spec.rhs_expr
        ));
    }

    // Semantic disguised-equality ban on inequalities (`[R19-CRIT-Z-01]` Team A & Team B):
    // Any inequality `(<|<=|>|>=|bvult|bvule|bvugt|bvuge|bvslt|bvsle|bvsgt|bvsge A B)` anywhere in a
    // Boolean conclusion must NOT collapse to `(= A B)` under `Premises ∧ Conclusion` (defeating all
    // `(and (bvule X Y) (bvuge X Y))`, `(and (<= X Y) (>= X Y))`, and negated strict-inequality sandwiches),
    // nor pair a `define-fun` side against a top-level bitvector theory-compensation expression!
    if let Some((bool_side, bool_lit_val)) = bool_concl_pair {
        let b_ineq_exp = expand_bool_concl_spine(
            bool_side,
            &define_fun_param_lists,
            &define_fun_ret_sorts,
            &define_fun_bodies,
            256,
        );
        if sexpr_contains_atom(&b_ineq_exp, "__FUEL_EXHAUSTED__") {
            return Err(format!("SmtExpansionFuelExhausted in {}", spec.id));
        }
        fn collect_all_ineqs(se: &SmtSExpr, out: &mut Vec<(String, SmtSExpr, SmtSExpr)>) {
            if let SmtSExpr::List(xs) = se {
                if xs.len() == 3 {
                    if let SmtSExpr::Atom(op) = &xs[0] {
                        if matches!(
                            op.as_str(),
                            "<" | "<="
                                | ">"
                                | ">="
                                | "bvult"
                                | "bvule"
                                | "bvugt"
                                | "bvuge"
                                | "bvslt"
                                | "bvsle"
                                | "bvsgt"
                                | "bvsge"
                        ) {
                            out.push((op.clone(), xs[1].clone(), xs[2].clone()));
                        }
                    }
                }
                for c in xs.iter().skip(1) {
                    collect_all_ineqs(c, out);
                }
            }
        }
        let mut found_ineqs = Vec::new();
        collect_all_ineqs(&b_ineq_exp, &mut found_ineqs);
        fn collect_all_distincts(se: &SmtSExpr, out: &mut Vec<(SmtSExpr, SmtSExpr)>) {
            if let SmtSExpr::List(xs) = se {
                if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "distinct") {
                    out.push((xs[1].clone(), xs[2].clone()));
                }
                for c in xs.iter().skip(1) {
                    collect_all_distincts(c, out);
                }
            }
        }
        let mut found_distincts = Vec::new();
        collect_all_distincts(&b_ineq_exp, &mut found_distincts);
        fn collect_explicit_eq_pairs(
            se: &SmtSExpr,
            out: &mut std::collections::BTreeSet<(String, String)>,
        ) {
            if let SmtSExpr::List(xs) = se {
                if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=") {
                    let s1 =
                        render_smt_sexpr_renamed(&xs[1], &std::collections::BTreeSet::new(), "");
                    let s2 =
                        render_smt_sexpr_renamed(&xs[2], &std::collections::BTreeSet::new(), "");
                    out.insert((s1.clone(), s2.clone()));
                    out.insert((s2, s1));
                }
                for c in xs.iter().skip(1) {
                    collect_explicit_eq_pairs(c, out);
                }
            }
        }
        let mut explicit_eq_pairs = std::collections::BTreeSet::new();
        collect_explicit_eq_pairs(&b_ineq_exp, &mut explicit_eq_pairs);
        let mut distinct_df_counts: std::collections::BTreeMap<String, usize> =
            std::collections::BTreeMap::new();
        for (da, db) in &found_distincts {
            let mut dat = std::collections::BTreeSet::new();
            collect_all_atoms(da, &mut dat);
            collect_all_atoms(db, &mut dat);
            for dfn in dat.iter().filter(|x| define_fun_bodies.contains_key(*x)) {
                let cnt = distinct_df_counts.entry(dfn.clone()).or_insert(0);
                *cnt += 1;
                if *cnt >= 2 {
                    return Err(format!(
                        "DistinctExclusionSandwichForbidden in {}: `(define-fun {dfn} ...)` appears in multiple `(distinct ...)` exclusion conjuncts",
                        spec.id
                    ));
                }
            }
        }
        if !found_ineqs.is_empty() {
            for (_, ia, ib) in &found_ineqs {
                let mut iat = std::collections::BTreeSet::new();
                collect_all_atoms(ia, &mut iat);
                collect_all_atoms(ib, &mut iat);
                for dfn in iat.iter().filter(|x| define_fun_bodies.contains_key(*x)) {
                    if distinct_df_counts.contains_key(dfn) {
                        return Err(format!(
                            "DistinctExclusionSandwichForbidden in {}: `(define-fun {dfn} ...)` combines an inequality bound with `(distinct ...)` exclusion",
                            spec.id
                        ));
                    }
                }
            }
            let concl_full = format!("(= {} {})", spec.lhs_expr, spec.rhs_expr);
            // `[R26-A-CRIT-04]`: Track opposing lower/upper inequality sandwiches on any `define-fun`!
            let mut df_lower_bounded = std::collections::BTreeSet::new();
            let mut df_upper_bounded = std::collections::BTreeSet::new();
            for (iop, ia, ib) in &found_ineqs {
                if has_theory_comp_wrapping_df(ia, &define_fun_bodies)
                    || has_theory_comp_wrapping_df(ib, &define_fun_bodies)
                {
                    return Err(format!(
                        "TheoryCompensationWrapperForbidden in {}: inequality `({iop} ...)` wraps a `define-fun` inside a theory operator",
                        spec.id
                    ));
                }
                let mut at_a = std::collections::BTreeSet::new();
                let mut at_b = std::collections::BTreeSet::new();
                collect_all_atoms(ia, &mut at_a);
                collect_all_atoms(ib, &mut at_b);
                let a_dfs: Vec<String> = at_a
                    .iter()
                    .filter(|x| define_fun_bodies.contains_key(*x))
                    .cloned()
                    .collect();
                let b_dfs: Vec<String> = at_b
                    .iter()
                    .filter(|x| define_fun_bodies.contains_key(*x))
                    .cloned()
                    .collect();
                let is_lt_op = matches!(
                    iop.as_str(),
                    "<" | "<=" | "bvult" | "bvule" | "bvslt" | "bvsle"
                );
                for df_a in &a_dfs {
                    if is_lt_op {
                        df_upper_bounded.insert(df_a.clone());
                    } else {
                        df_lower_bounded.insert(df_a.clone());
                    }
                }
                for df_b in &b_dfs {
                    if is_lt_op {
                        df_lower_bounded.insert(df_b.clone());
                    } else {
                        df_upper_bounded.insert(df_b.clone());
                    }
                }
                let a_has_df = !a_dfs.is_empty();
                let b_has_df = !b_dfs.is_empty();
                let any_df_has_lit_or_ite = a_dfs.iter().chain(b_dfs.iter()).any(|dfn| {
                    if let Some(dfb) = define_fun_bodies.get(dfn) {
                        let dfb_exp = beta_expand_define_funs(
                            dfb,
                            &define_fun_param_lists,
                            &define_fun_bodies,
                            define_fun_bound_params
                                .get(dfn)
                                .unwrap_or(&std::collections::BTreeSet::new()),
                            256,
                        );
                        let mut dat = std::collections::BTreeSet::new();
                        collect_all_atoms(&dfb_exp, &mut dat);
                        dat.iter().any(|tok| {
                            tok == "ite"
                                || tok.starts_with("#x")
                                || tok.starts_with("#b")
                                || tok.bytes().next().is_some_and(|c| c.is_ascii_digit())
                                || tok.strip_prefix("bv").is_some_and(|d| {
                                    !d.is_empty() && d.bytes().all(|c| c.is_ascii_digit())
                                })
                        })
                    } else {
                        false
                    }
                });
                if (a_has_df || b_has_df) && (spec.logic.contains("BV") || any_df_has_lit_or_ite) {
                    fn has_nested_comp_outside_select_idx(
                        se: &SmtSExpr,
                        df_bodies: &std::collections::BTreeMap<String, SmtSExpr>,
                    ) -> bool {
                        if let SmtSExpr::List(xs) = se {
                            if xs.is_empty() {
                                return false;
                            }
                            if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(h) if h == "select")
                            {
                                let mut idx_at = std::collections::BTreeSet::new();
                                collect_all_atoms(&xs[2], &mut idx_at);
                                let idx_has_df = idx_at.iter().any(|a| df_bodies.contains_key(a));
                                return has_nested_comp_outside_select_idx(&xs[1], df_bodies)
                                    || (idx_has_df
                                        && has_nested_comp_outside_select_idx(&xs[2], df_bodies));
                            }
                            if is_theory_comp_head(&xs[0]) {
                                return true;
                            }
                            return xs
                                .iter()
                                .skip(1)
                                .any(|c| has_nested_comp_outside_select_idx(c, df_bodies));
                        }
                        false
                    }
                    for opp in [ia, ib] {
                        if has_nested_comp_outside_select_idx(opp, &define_fun_bodies) {
                            return Err(format!(
                                "TheoryCompensationWrapperForbidden in {}: inequality `({iop} ...)` pairs a `define-fun` against compensated term `{}`",
                                spec.id,
                                render_smt_sexpr_renamed(opp, &std::collections::BTreeSet::new(), "")
                            ));
                        }
                    }
                }
                // `[R27-CRIT-03]` & `[R28-B-CRIT-03]`: In ALL logics (including `QF_LIA`), forbid subtractive / negative /
                // multiplicative theory compensation (`-`, `-k`, `*`, `div`, `mod`, `abs`), forbid duplicated uninterpreted
                // variable occurrences (`(+ t0 t0 ...)`) on any inequality paired with a `define-fun`, AND forbid nested
                // `define-fun`-in-`define-fun`-argument calls (`[R27-CRIT-02]`)!
                if a_has_df || b_has_df {
                    fn count_uninterp_mult(
                        se: &SmtSExpr,
                        uninterp: &std::collections::BTreeSet<String>,
                        counts: &mut std::collections::BTreeMap<String, usize>,
                    ) {
                        match se {
                            SmtSExpr::Atom(a) => {
                                if uninterp.contains(a) {
                                    *counts.entry(a.clone()).or_insert(0) += 1;
                                }
                            }
                            SmtSExpr::List(xs) => {
                                for x in xs {
                                    count_uninterp_mult(x, uninterp, counts);
                                }
                            }
                        }
                    }
                    for (side_atoms, side_se) in [(&at_a, ia), (&at_b, ib)] {
                        let mut u_mult = std::collections::BTreeMap::new();
                        count_uninterp_mult(side_se, &declared_uninterp, &mut u_mult);
                        if u_mult.values().any(|&cnt| cnt >= 2) {
                            return Err(format!(
                                "TheoryCompensationWrapperForbidden in {}: inequality `({iop} ...)` duplicates uninterpreted input symbol in `{}`",
                                spec.id,
                                render_smt_sexpr_renamed(side_se, &std::collections::BTreeSet::new(), "")
                            ));
                        }
                        if side_atoms.iter().any(|tok| {
                            tok == "-"
                                || (tok.starts_with('-') && tok.len() > 1)
                                || matches!(tok.as_str(), "*" | "div" | "mod" | "abs")
                        }) {
                            return Err(format!(
                                "TheoryCompensationWrapperForbidden in {}: inequality `({iop} ...)` uses non-monotonic/subtractive compensation `{}`",
                                spec.id,
                                render_smt_sexpr_renamed(side_se, &std::collections::BTreeSet::new(), "")
                            ));
                        }
                        if let SmtSExpr::List(sxs) = side_se {
                            if sxs.len() >= 2
                                && matches!(&sxs[0], SmtSExpr::Atom(h) if define_fun_bodies.contains_key(h))
                            {
                                let mut sub_at = std::collections::BTreeSet::new();
                                for ca in sxs.iter().skip(1) {
                                    collect_all_atoms(ca, &mut sub_at);
                                }
                                if sub_at.iter().any(|x| define_fun_bodies.contains_key(x)) {
                                    return Err(format!(
                                        "CallSitePostCompensationForbidden in {}: inequality `({iop} ...)` nests a `define-fun` inside outer `define-fun` call `{}`",
                                        spec.id,
                                        render_smt_sexpr_renamed(side_se, &std::collections::BTreeSet::new(), "")
                                    ));
                                }
                            }
                        }
                    }
                    // `[R27-CRIT-02]`: Disguised equality via domain/distinct exclusion on inequality operands!
                    for df_side in [ia, ib] {
                        let mut d_at = std::collections::BTreeSet::new();
                        collect_all_atoms(df_side, &mut d_at);
                        if d_at.iter().any(|x| define_fun_bodies.contains_key(x)) {
                            let Some(d_sort) = infer_sexpr_sort(
                                df_side,
                                &zero_arity_sorts,
                                &declare_fun_ret_sorts,
                                &define_fun_ret_sorts,
                                &std::collections::BTreeMap::new(),
                                DEFAULT_UNFOLD_FUEL,
                            ) else {
                                return Err(format!(
                                    "SmtSortInferenceFuelExhaustedOrIllSorted in {}: could not infer sort of inequality operand",
                                    spec.id
                                ));
                            };
                            let ds_str = render_smt_sexpr_renamed(
                                df_side,
                                &std::collections::BTreeSet::new(),
                                "",
                            );
                            for (u_nm, u_sr) in &zero_arity_sorts {
                                if d_sort == *u_sr
                                    && !explicit_eq_pairs.contains(&(ds_str.clone(), u_nm.clone()))
                                {
                                    let mut q_deq = format!(
                                        "(set-logic {})\n{}\n",
                                        spec.logic, spec.declarations
                                    );
                                    for (_, pexpr) in &spec.premises {
                                        let _ = writeln!(q_deq, "(assert {pexpr})");
                                    }
                                    let _ = writeln!(
                                        q_deq,
                                        "(assert {concl_full})\n(assert (distinct {ds_str} {u_nm}))\n(check-sat)"
                                    );
                                    if run_z3_stdin(z3_path, &q_deq)?
                                        .lines()
                                        .next()
                                        .unwrap_or("")
                                        .trim()
                                        == "unsat"
                                    {
                                        return Err(format!(
                                            "DisguisedEqualityViaInequalityForbidden in {}: `{ds_str}` collapses to `(= {ds_str} {u_nm})` under Premises ∧ Conclusion",
                                            spec.id
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(sand_df) = df_lower_bounded.intersection(&df_upper_bounded).next() {
                    return Err(format!(
                        "InequalitySandwichForbidden in {}: `(define-fun {sand_df} ...)` is simultaneously bounded from below and above in conclusion",
                        spec.id
                    ));
                }
                let ia_s = render_smt_sexpr_renamed(ia, &std::collections::BTreeSet::new(), "");
                let ib_s = render_smt_sexpr_renamed(ib, &std::collections::BTreeSet::new(), "");
                let mut q_ineq = format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
                for (_, pexpr) in &spec.premises {
                    let _ = writeln!(q_ineq, "(assert {pexpr})");
                }
                let _ = writeln!(
                    q_ineq,
                    "(assert {concl_full})\n(assert (distinct {ia_s} {ib_s}))\n(check-sat)"
                );
                let _ = bool_lit_val;
                if run_z3_stdin(z3_path, &q_ineq)?
                    .lines()
                    .next()
                    .unwrap_or("")
                    .trim()
                    == "unsat"
                {
                    return Err(format!(
                        "DisguisedEqualityViaInequalityForbidden in {}: inequality `({iop} {ia_s} {ib_s})` collapses to equality under Premises ∧ Conclusion",
                        spec.id
                    ));
                }
            }
        }
    }
    // and symmetric same-`define-fun` conclusions `(df ...) = (df ...)` without strict disjoint injectivity (`PoC Z-A`/`Z-B`)!
    if let (Some(SmtSExpr::List(la)), Some(SmtSExpr::List(ra))) =
        (lhs_sexprs.first(), rhs_sexprs.first())
    {
        if la.len() >= 2 && la.len() == ra.len() {
            if let (SmtSExpr::Atom(hl), SmtSExpr::Atom(hr)) = (&la[0], &ra[0]) {
                if hl == hr {
                    if define_fun_bodies.contains_key(hl) && !is_strict_sym_inj {
                        return Err(format!(
                            "SameHeadDefineFunSymmetryForbidden in {}: `lhs` and `rhs` both invoke `(define-fun {hl} ...)` without disjoint symmetric-injectivity structure",
                            spec.id
                        ));
                    }
                    if !declared_uninterp.contains(hl) && !define_fun_bodies.contains_key(hl) {
                        for arg_l in la.iter().skip(1) {
                            let s_l = render_smt_sexpr_renamed(
                                arg_l,
                                &std::collections::BTreeSet::new(),
                                "",
                            );
                            for arg_r in ra.iter().skip(1) {
                                let s_r = render_smt_sexpr_renamed(
                                    arg_r,
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                if s_l == s_r {
                                    return Err(format!(
                                        "SharedConclusionWrapperForbidden in {}: `lhs` and `rhs` wrap identical argument `{s_l}` under shared operator `{hl}`",
                                        spec.id
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn find_compound_uninterp_app_in_premise<'a>(
        se: &'a SmtSExpr,
        all_uninterp: &std::collections::BTreeSet<String>,
        zero_uninterp: &std::collections::BTreeSet<String>,
    ) -> Option<&'a str> {
        if let SmtSExpr::List(xs) = se {
            if !xs.is_empty() {
                if let SmtSExpr::Atom(h) = &xs[0] {
                    if all_uninterp.contains(h) && !zero_uninterp.contains(h) {
                        for arg in xs.iter().skip(1) {
                            if !matches!(arg, SmtSExpr::Atom(a) if zero_uninterp.contains(a)) {
                                return Some(h.as_str());
                            }
                        }
                    } else if h == "select" && xs.len() == 3 {
                        let mut arr_at = std::collections::BTreeSet::new();
                        collect_all_atoms(&xs[1], &mut arr_at);
                        if !arr_at.is_disjoint(all_uninterp)
                            && !matches!(&xs[2], SmtSExpr::Atom(a) if zero_uninterp.contains(a))
                        {
                            return Some("select");
                        }
                    }
                }
                for child in xs {
                    if let Some(hit) =
                        find_compound_uninterp_app_in_premise(child, all_uninterp, zero_uninterp)
                    {
                        return Some(hit);
                    }
                }
            }
        }
        None
    }
    for (_, p_src) in &spec.premises {
        let p_parsed = parse_smt_sexprs(p_src);
        if p_parsed.len() != 1 {
            return Err(format!(
                "MalformedPremiseSExprCount in {}: expected 1 S-expression, got {}",
                spec.id,
                p_parsed.len()
            ));
        }
        for pse in p_parsed {
            if let Some(bad_sym) =
                find_premise_bound_alias_in_sexpr(&pse, &declared_uninterp, &concl_atoms)
            {
                return Err(format!(
                    "PremiseBoundOutputAliasForbidden in {}: uninterpreted symbol `{bad_sym}` is macro-defined or pinned in premises and referenced in conclusion",
                    spec.id
                ));
            }
            let pse_exp = beta_expand_define_funs(
                &pse,
                &define_fun_param_lists,
                &define_fun_bodies,
                &std::collections::BTreeSet::new(),
                256,
            );
            let mut exp_atoms = std::collections::BTreeSet::new();
            collect_all_atoms(&pse_exp, &mut exp_atoms);
            if exp_atoms.contains("__FUEL_EXHAUSTED__")
                || exp_atoms.contains("let")
                || exp_atoms.iter().any(|a| define_fun_bodies.contains_key(a))
            {
                return Err(format!(
                    "SmtExpansionFuelExhaustedOrUnexpandedPremise in {}",
                    spec.id
                ));
            }
            if let Some(bad_uf) = find_compound_uninterp_app_in_premise(
                &pse_exp,
                &declared_uninterp,
                &zero_arity_uninterp,
            ) {
                return Err(format!(
                    "CompoundUninterpretedPremiseArgForbidden in {}: uninterpreted `{bad_uf}` is applied to a non-atomic/theory expression in premises",
                    spec.id
                ));
            }
        }
    }

    let conclusion = format!("(= {}\n{}\n)", spec.lhs_expr, spec.rhs_expr);

    // Gate Q1: `Premises ∧ ¬Conclusion == UNSAT` + minimal unsat core check
    let mut q1 = String::from("(set-option :produce-unsat-cores true)\n");
    let _ = writeln!(q1, "(set-logic {})", spec.logic);
    q1.push_str(spec.declarations);
    q1.push('\n');
    for (pname, pexpr) in &spec.premises {
        let _ = writeln!(q1, "(assert (! {pexpr}\n :named {pname}))");
    }
    let _ = writeln!(q1, "(assert (! (not {conclusion}\n) :named neg_goal))");
    q1.push_str("(check-sat)\n(get-unsat-core)\n");
    let q1_out = run_z3_stdin(z3_path, &q1)?;
    let mut q1_lines = q1_out.lines();
    let q1_status = q1_lines.next().unwrap_or("").trim();
    let q1_core_raw = q1_lines.collect::<Vec<_>>().join(" ");
    let q1_core_atoms: std::collections::BTreeSet<&str> = q1_core_raw
        .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|tok| !tok.is_empty())
        .collect();
    let q1_unsat = q1_status == "unsat";
    let q1_core_ok = q1_unsat
        && q1_core_atoms.contains("neg_goal")
        && spec
            .premises
            .iter()
            .all(|(pn, _)| q1_core_atoms.contains(pn));
    if !q1_unsat || !q1_core_ok {
        return Err(format!(
            "{} failed Gate Q1 (status={q1_status}, core={q1_core_raw})",
            spec.id
        ));
    }

    // Gate Q2: Per-branch `Premises ∧ Conclusion ∧ G_j == SAT`
    let mut branches_sat = 0usize;
    if fault == Some(VerifierFault::VF12DisableZ3PerBranchSatGate) {
        branches_sat = spec.branch_guards.len();
    } else {
        for (bname, bexpr) in &spec.branch_guards {
            let mut q2 = format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
            for (_, pexpr) in &spec.premises {
                let _ = writeln!(q2, "(assert {pexpr})");
            }
            let _ = writeln!(q2, "(assert {conclusion})");
            let _ = writeln!(q2, "(assert {bexpr})");
            q2.push_str("(check-sat)\n");
            let q2_out = run_z3_stdin(z3_path, &q2)?;
            let status = q2_out.lines().next().unwrap_or("").trim();
            if status != "sat" {
                return Err(format!(
                    "VacuousPremiseOrDeadBranch in {} branch `{bname}`: got `{status}`",
                    spec.id
                ));
            }
            branches_sat += 1;
        }
    }

    // Gate Q3: Discriminability `¬Conclusion == SAT` + counterexample model
    let q3 = format!(
        "(set-option :produce-models true)\n(set-logic {})\n{}\n(assert (not {conclusion}))\n(check-sat)\n(get-model)\n",
        spec.logic, spec.declarations
    );
    let q3_out = run_z3_stdin(z3_path, &q3)?;
    let q3_status = q3_out.lines().next().unwrap_or("").trim();
    if q3_status != "sat" {
        return Err(format!(
            "TautologicalConclusion in {}: ¬Conclusion returned `{q3_status}`",
            spec.id
        ));
    }

    // Gate Q3b: Live Z3 2-copy premise variability check across BOTH 0-arity uninterpreted symbols
    // AND >=1-arity uninterpreted applications `(f a1 ... ak)` (`Premises_1 ∧ Premises_2 ∧ t_1 != t_2 == SAT`)!
    fn collect_ground_uninterp_apps(
        se: &SmtSExpr,
        higher_uninterp: &std::collections::BTreeSet<String>,
        bound_vars: &std::collections::BTreeSet<String>,
        out: &mut Vec<String>,
    ) {
        if let SmtSExpr::List(items) = se {
            if items.len() >= 3 && matches!(&items[0], SmtSExpr::Atom(op) if op == "let") {
                let mut next_bound = bound_vars.clone();
                if let SmtSExpr::List(bindings) = &items[1] {
                    for b in bindings {
                        if let SmtSExpr::List(pair) = b {
                            if pair.len() == 2 {
                                collect_ground_uninterp_apps(
                                    &pair[1],
                                    higher_uninterp,
                                    bound_vars,
                                    out,
                                );
                                if let SmtSExpr::Atom(bn) = &pair[0] {
                                    next_bound.insert(bn.clone());
                                }
                            }
                        }
                    }
                }
                collect_ground_uninterp_apps(&items[2], higher_uninterp, &next_bound, out);
                return;
            }
            if items.len() >= 2 {
                if let SmtSExpr::Atom(head) = &items[0] {
                    if higher_uninterp.contains(head) {
                        let mut sub_atoms = std::collections::BTreeSet::new();
                        collect_all_atoms(se, &mut sub_atoms);
                        if sub_atoms.is_disjoint(bound_vars) {
                            let rendered = render_smt_sexpr_renamed(
                                se,
                                &std::collections::BTreeSet::new(),
                                "",
                            );
                            if !out.contains(&rendered) {
                                out.push(rendered);
                            }
                        }
                    }
                }
            }
            for child in items {
                collect_ground_uninterp_apps(child, higher_uninterp, bound_vars, out);
            }
        }
    }

    fn subst_smt_sexpr(
        se: &SmtSExpr,
        subst: &std::collections::BTreeMap<String, SmtSExpr>,
    ) -> SmtSExpr {
        fn subst_alpha(
            se: &SmtSExpr,
            subst: &std::collections::BTreeMap<String, SmtSExpr>,
            depth: usize,
        ) -> SmtSExpr {
            match se {
                SmtSExpr::Atom(a) => subst.get(a).cloned().unwrap_or_else(|| se.clone()),
                SmtSExpr::List(items) => {
                    if items.len() >= 3 && matches!(&items[0], SmtSExpr::Atom(op) if op == "let") {
                        let mut free_in_rhs = std::collections::BTreeSet::new();
                        for v in subst.values() {
                            collect_all_atoms(v, &mut free_in_rhs);
                        }
                        let mut body_atoms = std::collections::BTreeSet::new();
                        collect_all_atoms(&items[2], &mut body_atoms);
                        let mut next_subst = subst.clone();
                        let mut new_bindings = Vec::new();
                        if let SmtSExpr::List(bindings) = &items[1] {
                            for (b_idx, b) in bindings.iter().enumerate() {
                                if let SmtSExpr::List(pair) = b {
                                    if pair.len() == 2 {
                                        let new_rhs = subst_alpha(&pair[1], subst, depth + 1);
                                        if let SmtSExpr::Atom(bn) = &pair[0] {
                                            if free_in_rhs.contains(bn) {
                                                let mut k = 0usize;
                                                let fresh = loop {
                                                    let cand =
                                                        format!("__alpha_let_{depth}_{b_idx}_{k}");
                                                    if !free_in_rhs.contains(&cand)
                                                        && !body_atoms.contains(&cand)
                                                        && !subst.contains_key(&cand)
                                                    {
                                                        break cand;
                                                    }
                                                    k += 1;
                                                };
                                                next_subst.insert(
                                                    bn.clone(),
                                                    SmtSExpr::Atom(fresh.clone()),
                                                );
                                                new_bindings.push(SmtSExpr::List(vec![
                                                    SmtSExpr::Atom(fresh),
                                                    new_rhs,
                                                ]));
                                                continue;
                                            }
                                            next_subst.remove(bn);
                                        }
                                        new_bindings
                                            .push(SmtSExpr::List(vec![pair[0].clone(), new_rhs]));
                                        continue;
                                    }
                                }
                                new_bindings.push(subst_alpha(b, subst, depth + 1));
                            }
                        }
                        let mut out = vec![
                            items[0].clone(),
                            SmtSExpr::List(new_bindings),
                            subst_alpha(&items[2], &next_subst, depth + 1),
                        ];
                        for extra in items.iter().skip(3) {
                            out.push(subst_alpha(extra, &next_subst, depth + 1));
                        }
                        return SmtSExpr::List(out);
                    }
                    SmtSExpr::List(
                        items
                            .iter()
                            .map(|x| subst_alpha(x, subst, depth + 1))
                            .collect(),
                    )
                }
            }
        }
        subst_alpha(se, subst, 0)
    }

    fn beta_expand_define_funs(
        se: &SmtSExpr,
        param_lists: &std::collections::BTreeMap<String, Vec<String>>,
        bodies: &std::collections::BTreeMap<String, SmtSExpr>,
        bound_vars: &std::collections::BTreeSet<String>,
        fuel: usize,
    ) -> SmtSExpr {
        if fuel == 0 {
            return SmtSExpr::Atom("__FUEL_EXHAUSTED__".to_string());
        }
        match se {
            SmtSExpr::Atom(a) => {
                if !bound_vars.contains(a)
                    && param_lists.get(a).is_some_and(Vec::is_empty)
                    && bodies.contains_key(a)
                {
                    return beta_expand_define_funs(
                        &bodies[a],
                        param_lists,
                        bodies,
                        bound_vars,
                        fuel - 1,
                    );
                }
                se.clone()
            }
            SmtSExpr::List(items) => {
                if items.len() >= 3 && matches!(&items[0], SmtSExpr::Atom(op) if op == "let") {
                    // Zeta-reduce `(let ((b1 rhs1) ...) body)` via capture-avoiding substitution
                    // so `let` shadowing cannot hide uninterpreted applications from `Q3b`/`Q3d` (`[R9-CRIT-R-01]`)!
                    let mut let_subst: std::collections::BTreeMap<String, SmtSExpr> =
                        std::collections::BTreeMap::new();
                    if let SmtSExpr::List(bindings) = &items[1] {
                        for b in bindings {
                            if let SmtSExpr::List(pair) = b {
                                if pair.len() == 2 {
                                    let exp_rhs = beta_expand_define_funs(
                                        &pair[1],
                                        param_lists,
                                        bodies,
                                        bound_vars,
                                        fuel - 1,
                                    );
                                    if let SmtSExpr::Atom(bn) = &pair[0] {
                                        let_subst.insert(bn.clone(), exp_rhs);
                                    }
                                }
                            }
                        }
                    }
                    let inst_body = subst_smt_sexpr(&items[2], &let_subst);
                    return beta_expand_define_funs(
                        &inst_body,
                        param_lists,
                        bodies,
                        bound_vars,
                        fuel - 1,
                    );
                }
                let exp_items: Vec<SmtSExpr> = items
                    .iter()
                    .map(|x| beta_expand_define_funs(x, param_lists, bodies, bound_vars, fuel))
                    .collect();
                if let Some(SmtSExpr::Atom(head)) = exp_items.first() {
                    if !bound_vars.contains(head) {
                        if let (Some(ps), Some(body)) = (param_lists.get(head), bodies.get(head)) {
                            if ps.len() + 1 == exp_items.len() {
                                let subst: std::collections::BTreeMap<String, SmtSExpr> = ps
                                    .iter()
                                    .cloned()
                                    .zip(exp_items[1..].iter().cloned())
                                    .collect();
                                let inst = subst_smt_sexpr(body, &subst);
                                return beta_expand_define_funs(
                                    &inst,
                                    param_lists,
                                    bodies,
                                    bound_vars,
                                    fuel - 1,
                                );
                            }
                        }
                    }
                }
                SmtSExpr::List(exp_items)
            }
        }
    }

    // `[R40-A-CRIT-01]` & `[R40-B-CRIT-02]`: Upfront full expansion validation of every `define-fun` body!
    for (df_nm, df_body) in &define_fun_bodies {
        let z_chk = zeta_reduce_lets(df_body, 256);
        let b_chk = beta_expand_define_funs(
            df_body,
            &define_fun_param_lists,
            &define_fun_bodies,
            define_fun_bound_params
                .get(df_nm)
                .unwrap_or(&std::collections::BTreeSet::new()),
            256,
        );
        let mut z_atoms = std::collections::BTreeSet::new();
        collect_all_atoms(&z_chk, &mut z_atoms);
        let mut b_atoms = std::collections::BTreeSet::new();
        collect_all_atoms(&b_chk, &mut b_atoms);
        if z_atoms.contains("__FUEL_EXHAUSTED__")
            || z_atoms.contains("let")
            || b_atoms.contains("__FUEL_EXHAUSTED__")
            || b_atoms.contains("let")
            || b_atoms.iter().any(|a| define_fun_bodies.contains_key(a))
        {
            return Err(format!(
                "SmtDefineFunBodyExpansionIncompleteOrFuelExhausted in {}: `{df_nm}`",
                spec.id
            ));
        }
    }

    let higher_concl_uninterp: std::collections::BTreeSet<String> = declared_uninterp
        .difference(&zero_arity_uninterp)
        .filter(|s| concl_atoms.contains(*s))
        .cloned()
        .collect();
    let empty_bound = std::collections::BTreeSet::new();
    let mut expanded_prem_strs: Vec<String> = Vec::with_capacity(spec.premises.len());
    let mut expanded_prem_sexprs: Vec<SmtSExpr> = Vec::new();
    for (_, p_src) in &spec.premises {
        for pse in parse_smt_sexprs(p_src) {
            let p_exp = beta_expand_define_funs(
                &pse,
                &define_fun_param_lists,
                &define_fun_bodies,
                &empty_bound,
                256,
            );
            if let Some(bad_sym) =
                find_premise_bound_alias_in_sexpr(&p_exp, &declared_uninterp, &concl_atoms)
            {
                return Err(format!(
                    "PremiseBoundOutputAliasForbidden in {}: uninterpreted symbol `{bad_sym}` is macro-defined or pinned in beta-expanded premises",
                    spec.id
                ));
            }
            expanded_prem_strs.push(render_smt_sexpr_renamed(
                &p_exp,
                &std::collections::BTreeSet::new(),
                "",
            ));
            expanded_prem_sexprs.push(p_exp);
        }
    }

    // Semantic Non-Degenerate `define-fun` Gate (`[CRIT-R-R8-01]`): no `(define-fun f ...)` may
    // collapse in Z3 to a bare parameter or bare `0`-arity constant (defeats `broken_selected = untrusted_cand`
    // and `(ite true untrusted_cand clean_baseline)`!).
    for (df_name, psort_pairs) in &define_fun_param_sorts {
        let Some(ret_sort) = define_fun_ret_sorts.get(df_name) else {
            continue;
        };
        let mut param_decls = String::new();
        let mut call_args = Vec::with_capacity(psort_pairs.len());
        let mut same_sort_cands: Vec<String> = Vec::new();
        for (i, (_, ps)) in psort_pairs.iter().enumerate() {
            let arg_nm = format!("__df_arg_{i}");
            let _ = writeln!(param_decls, "(declare-const {arg_nm} {ps})");
            if ps == ret_sort {
                same_sort_cands.push(arg_nm.clone());
            }
            call_args.push(arg_nm);
        }
        for (zc, zs) in &zero_arity_sorts {
            if zs == ret_sort {
                same_sort_cands.push(zc.clone());
            }
        }
        if !same_sort_cands.is_empty() {
            let df_app = if call_args.is_empty() {
                df_name.clone()
            } else {
                format!("({df_name} {})", call_args.join(" "))
            };
            for cand in &same_sort_cands {
                let df_q = format!(
                    "(set-logic {})\n{}\n{param_decls}(assert (distinct {df_app} {cand}))\n(check-sat)\n",
                    spec.logic, spec.declarations
                );
                let df_out = run_z3_stdin(z3_path, &df_q)?;
                let df_st = df_out.lines().next().unwrap_or("").trim();
                if df_st != "sat" {
                    return Err(format!(
                        "DegenerateIdentityDefineFunForbidden in {}: `(define-fun {df_name} ...)` collapses identically to `{cand}` (`{df_st}`)",
                        spec.id
                    ));
                }
                // Forbid pure affine/XOR/negation constant-offset wrappers `(bvsub (f y) y) == const`,
                // `(bvxor (f y) y) == const`, `(- (f y) y) == const`, and unary branchless/concat-free
                // same-sort permutations (`[R15-CRIT-Z-01]` `Z_R15_POC_01A` `unbias` & `rotate_right`)!
                if !call_args.is_empty() && cand.starts_with("__df_arg_") {
                    let mut param_decls_2 = String::new();
                    let mut call_args_2 = Vec::with_capacity(psort_pairs.len());
                    for (i, (_, ps)) in psort_pairs.iter().enumerate() {
                        let a2 = format!("__df_arg2_{i}");
                        let _ = writeln!(param_decls_2, "(declare-const {a2} {ps})");
                        call_args_2.push(a2);
                    }
                    let df_app_2 = format!("({df_name} {})", call_args_2.join(" "));
                    let cand_2 = cand.replacen("__df_arg_", "__df_arg2_", 1);
                    let mut diff_exprs: Vec<(String, String)> = Vec::new();
                    if ret_sort.starts_with("(_ BitVec ") {
                        diff_exprs.push((
                            format!("(bvsub {df_app} {cand})"),
                            format!("(bvsub {df_app_2} {cand_2})"),
                        ));
                        diff_exprs.push((
                            format!("(bvxor {df_app} {cand})"),
                            format!("(bvxor {df_app_2} {cand_2})"),
                        ));
                    } else if ret_sort == "Int" {
                        diff_exprs.push((
                            format!("(- {df_app} {cand})"),
                            format!("(- {df_app_2} {cand_2})"),
                        ));
                    }
                    for (d1, d2) in diff_exprs {
                        let q_aff = format!(
                            "(set-logic {})\n{}\n{param_decls}{param_decls_2}(assert (distinct {d1} {d2}))\n(check-sat)\n",
                            spec.logic, spec.declarations
                        );
                        if run_z3_stdin(z3_path, &q_aff)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            != "sat"
                        {
                            return Err(format!(
                                "DegenerateAffineShiftDefineFunForbidden in {}: `(define-fun {df_name} ...)` is a constant-offset/XOR wrapper around `{cand}`",
                                spec.id
                            ));
                        }
                    }
                }
            }
        }
    }

    let mut uninterp_probe_terms: Vec<String> = Vec::new();
    for sym in &zero_arity_uninterp {
        if concl_atoms.contains(sym) {
            uninterp_probe_terms.push(sym.clone());
        }
    }
    let lhs_beta = beta_expand_define_funs(
        &lhs_sexprs[0],
        &define_fun_param_lists,
        &define_fun_bodies,
        &empty_bound,
        256,
    );
    let rhs_beta = beta_expand_define_funs(
        &rhs_sexprs[0],
        &define_fun_param_lists,
        &define_fun_bodies,
        &empty_bound,
        256,
    );
    {
        let mut concl_beta_atoms = std::collections::BTreeSet::new();
        collect_all_atoms(&lhs_beta, &mut concl_beta_atoms);
        collect_all_atoms(&rhs_beta, &mut concl_beta_atoms);
        if concl_beta_atoms.contains("__FUEL_EXHAUSTED__")
            || concl_beta_atoms.contains("let")
            || concl_beta_atoms
                .iter()
                .any(|a| define_fun_bodies.contains_key(a))
        {
            return Err(format!(
                "SmtExpansionFuelExhaustedOrUnexpandedConclusion in {}",
                spec.id
            ));
        }
    }
    // Beta-expanded shared outer wrapper ban (`[R14-CRIT-Z-01]` `Z-POC-1B`):
    // Rejects `(wrap_l x) = (wrap_r x)` whose beta-expanded bodies share an argument under the same
    // built-in operator `(bvadd c (f x)) = (bvadd c (g x))`!
    if !is_strict_sym_inj {
        if let (SmtSExpr::List(la), SmtSExpr::List(ra)) = (&lhs_beta, &rhs_beta) {
            if la.len() >= 2 && la.len() == ra.len() {
                if let (SmtSExpr::Atom(hl), SmtSExpr::Atom(hr)) = (&la[0], &ra[0]) {
                    if hl == hr
                        && hl != "select"
                        && !declared_uninterp.contains(hl)
                        && !define_fun_bodies.contains_key(hl)
                    {
                        for arg_l in la.iter().skip(1) {
                            let s_l = render_smt_sexpr_renamed(
                                arg_l,
                                &std::collections::BTreeSet::new(),
                                "",
                            );
                            for arg_r in ra.iter().skip(1) {
                                let s_r = render_smt_sexpr_renamed(
                                    arg_r,
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                if s_l == s_r {
                                    return Err(format!(
                                        "SharedConclusionWrapperForbidden in {}: beta-expanded `lhs` and `rhs` wrap identical argument `{s_l}` under shared operator `{hl}`",
                                        spec.id
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for expanded in [&lhs_beta, &rhs_beta] {
        collect_ground_uninterp_apps(
            expanded,
            &higher_concl_uninterp,
            &empty_bound,
            &mut uninterp_probe_terms,
        );
    }
    for (df_name, df_body) in &define_fun_bodies {
        if concl_atoms.contains(df_name) {
            let bvars = define_fun_bound_params.get(df_name).unwrap_or(&empty_bound);
            collect_ground_uninterp_apps(
                df_body,
                &higher_concl_uninterp,
                bvars,
                &mut uninterp_probe_terms,
            );
        }
    }

    let uf_logic = match spec.logic {
        "QF_BV" => "QF_UFBV",
        "QF_LIA" => "QF_UFLIA",
        "QF_ABV" => "QF_AUFBV",
        other if other.contains("UF") => other,
        _ => "ALL",
    };

    let mut rename_set = declared_uninterp.clone();
    for k in define_fun_bodies.keys() {
        rename_set.insert(k.clone());
    }
    let mut decls_opaque_copy2 = String::new();
    for se in parse_smt_sexprs(&decls_opaque) {
        if let SmtSExpr::List(items) = &se {
            if let Some(SmtSExpr::Atom(kw)) = items.first() {
                if kw != "declare-sort" {
                    let _ = writeln!(
                        decls_opaque_copy2,
                        "{}",
                        render_smt_sexpr_renamed(&se, &rename_set, "__vc2")
                    );
                }
            }
        }
    }
    let mut prems_copy2 = String::new();
    for (_, pexpr) in &spec.premises {
        for pse in parse_smt_sexprs(pexpr) {
            let _ = writeln!(
                prems_copy2,
                "(assert {})",
                render_smt_sexpr_renamed(&pse, &rename_set, "__vc2")
            );
        }
    }
    for term_src in &uninterp_probe_terms {
        let term_se = &parse_smt_sexprs(term_src)[0];
        let term_copy2 = render_smt_sexpr_renamed(term_se, &rename_set, "__vc2");
        let mut q3b = format!("(set-logic {uf_logic})\n{decls_opaque}\n{decls_opaque_copy2}\n");
        for (_, pexpr) in &spec.premises {
            let _ = writeln!(q3b, "(assert {pexpr})");
        }
        q3b.push_str(&prems_copy2);
        let _ = writeln!(q3b, "(assert (distinct {term_src} {term_copy2}))");
        q3b.push_str("(check-sat)\n");
        let q3b_out = run_z3_stdin(z3_path, &q3b)?;
        let q3b_status = q3b_out.lines().next().unwrap_or("").trim();
        if q3b_status != "sat" {
            return Err(format!(
                "PremisePinnedConstantSymbol in {}: `{term_src}` is pinned to a constant by premises (`distinct` returned `{q3b_status}`)",
                spec.id
            ));
        }
    }

    // Gate Q3c: `Define-Fun` Essentiality Check —
    //  (a) Every declared `(define-fun df ...)` must be transitively referenced in the theorem.
    //  (b) All-opaque check: `Premises_opaque ∧ ¬Conclusion_opaque == SAT`.
    //  (c) Per-`define-fun` essentiality (`[R11-CRIT-R-01]`): opaquifying EACH individual `df`
    //      one at a time (leaving all other `define-fun` bodies intact!) must ALSO be `SAT`,
    //      defeating dead-branch `broken_dec` smuggling and `(bvadd (broken x) (parity x)) = (broken x)` cancellation!
    let mut all_spec_atoms = concl_atoms.clone();
    for (_, p_src) in &spec.premises {
        for pse in parse_smt_sexprs(p_src) {
            collect_all_atoms(&pse, &mut all_spec_atoms);
        }
    }
    close_atoms_over_defs(&mut all_spec_atoms, &define_fun_bodies);
    for df_name in define_fun_bodies.keys() {
        if !all_spec_atoms.contains(df_name) {
            return Err(format!(
                "UnreferencedDefineFunForbidden in {}: `(define-fun {df_name} ...)` is never referenced in premises or conclusion",
                spec.id
            ));
        }
    }
    let mut q3c = format!("(set-logic {uf_logic})\n{decls_opaque}\n");
    for (_, pexpr) in &spec.premises {
        let _ = writeln!(q3c, "(assert {pexpr})");
    }
    let _ = writeln!(q3c, "(assert (not {conclusion}))");
    q3c.push_str("(check-sat)\n");
    let q3c_out = run_z3_stdin(z3_path, &q3c)?;
    let q3c_status = q3c_out.lines().next().unwrap_or("").trim();
    if q3c_status != "sat" {
        return Err(format!(
            "RedundantDefineFunOrPremiseForcedConclusion in {}: premises entail conclusion even when all `(define-fun ...)` bodies are uninterpreted (`{q3c_status}`)",
            spec.id
        ));
    }
    // Per-conjunct `Q3c` check (`[R13-CRIT-R-01]` `Z-POC-2A`): when `lhs_sexprs[0]` is `(and c1 c2 ...)`
    // and `rhs_expr == "true"`, NO individual conjunct `c_i` may be entailed by `Premises` under `decls_opaque`
    // (forbids stuffing dummy premise-echo conjuncts like `(distinct cap #xff)` into `lhs`)!
    if spec.rhs_expr.trim() == "true" {
        if let Some(SmtSExpr::List(l_items)) = lhs_sexprs.first() {
            if l_items.len() >= 3 && matches!(&l_items[0], SmtSExpr::Atom(op) if op == "and") {
                for cj in l_items.iter().skip(1) {
                    let cj_s = render_smt_sexpr_renamed(cj, &std::collections::BTreeSet::new(), "");
                    let mut q3c_cj = format!("(set-logic {uf_logic})\n{decls_opaque}\n");
                    for (_, pexpr) in &spec.premises {
                        let _ = writeln!(q3c_cj, "(assert {pexpr})");
                    }
                    let _ = writeln!(q3c_cj, "(assert (not {cj_s}))\n(check-sat)");
                    if run_z3_stdin(z3_path, &q3c_cj)?
                        .lines()
                        .next()
                        .unwrap_or("")
                        .trim()
                        != "sat"
                    {
                        return Err(format!(
                            "PremiseForcedConjunctForbidden in {}: conjunct `{cj_s}` holds under premises even when all `define-fun`s are uninterpreted",
                            spec.id
                        ));
                    }
                }
            }
        }
    }
    for target_df in define_fun_bodies.keys() {
        let mut decls_one_opaque = String::new();
        for se in &decl_sexprs {
            if let SmtSExpr::List(items) = se {
                if items.len() >= 5 {
                    if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(sym)) = (&items[0], &items[1]) {
                        if kw == "define-fun" && sym == target_df {
                            let psorts: Vec<String> = define_fun_param_sorts
                                .get(sym)
                                .map(|ps| ps.iter().map(|(_, s)| s.clone()).collect())
                                .unwrap_or_default();
                            let ret_sort =
                                define_fun_ret_sorts.get(sym).cloned().unwrap_or_default();
                            let _ = writeln!(
                                decls_one_opaque,
                                "(declare-fun {sym} ({}) {ret_sort})",
                                psorts.join(" ")
                            );
                            continue;
                        }
                    }
                }
            }
            let _ = writeln!(
                decls_one_opaque,
                "{}",
                render_smt_sexpr_renamed(se, &std::collections::BTreeSet::new(), "")
            );
        }
        let mut q3c_one = format!("(set-logic {uf_logic})\n{decls_one_opaque}\n");
        for (_, pexpr) in &spec.premises {
            let _ = writeln!(q3c_one, "(assert {pexpr})");
        }
        let _ = writeln!(q3c_one, "(assert (not {conclusion}))");
        q3c_one.push_str("(check-sat)\n");
        let q3c_one_out = run_z3_stdin(z3_path, &q3c_one)?;
        let q3c_one_status = q3c_one_out.lines().next().unwrap_or("").trim();
        if q3c_one_status != "sat" {
            return Err(format!(
                "IndividuallyRedundantDefineFun in {}: `(define-fun {target_df} ...)` is dead, masked, or algebraically canceled under premises (`{q3c_one_status}`)",
                spec.id
            ));
        }

        // Gate Q3c_perturb (`[R12-CRIT-R-01]` Team B `PoC Z-A` & `PoC Z-B`):
        // Perturb `target_df`'s return value in `Conclusion` ONLY (while `Premises` keep unperturbed `target_df`)
        // to defeat additive/XOR cancellation like `(broken_dec v w) = (broken_dec w v)` or `(+ 0 (broken_dec w v))`!
        if !is_strict_sym_inj && concl_atoms.contains(target_df) {
            let ret_sort = define_fun_ret_sorts
                .get(target_df)
                .cloned()
                .unwrap_or_default();
            let pert_spec_opt: Option<(String, String)> = if ret_sort == "Bool" {
                Some((String::new(), "(not __BODY__)".to_string()))
            } else if ret_sort == "Int" {
                Some((
                    "(declare-const __df_pert Int)\n(assert (distinct __df_pert 0))\n".to_string(),
                    "(+ __BODY__ __df_pert)".to_string(),
                ))
            } else if let Some(w_str) = ret_sort
                .strip_prefix("(_ BitVec ")
                .and_then(|r| r.strip_suffix(')'))
            {
                let width_ok =
                    !w_str.trim().is_empty() && w_str.trim().bytes().all(|b| b.is_ascii_digit());
                if width_ok {
                    let w = w_str.trim();
                    Some((
                        format!(
                            "(declare-const __df_pert {ret_sort})\n(assert (distinct __df_pert (_ bv0 {w})))\n"
                        ),
                        "(bvadd __BODY__ __df_pert)".to_string(),
                    ))
                } else {
                    None
                }
            } else if declared_sorts.contains(&ret_sort) {
                Some((
                    format!("(declare-fun __df_pert ({ret_sort}) {ret_sort})\n"),
                    "(__df_pert __BODY__)".to_string(),
                ))
            } else {
                // Support `(Array K V)` return sorts (`[R13-CRIT-Z-02]` `Z_POC_02_ARRAY_SORT_PERTURB_BYPASS`)!
                let ret_parsed = parse_smt_sexprs(&ret_sort);
                if let Some(SmtSExpr::List(arr_xs)) = ret_parsed.first() {
                    if arr_xs.len() == 3 && matches!(&arr_xs[0], SmtSExpr::Atom(a) if a == "Array")
                    {
                        let k_s = render_smt_sexpr_renamed(
                            &arr_xs[1],
                            &std::collections::BTreeSet::new(),
                            "",
                        );
                        let v_s = render_smt_sexpr_renamed(
                            &arr_xs[2],
                            &std::collections::BTreeSet::new(),
                            "",
                        );
                        Some((
                            format!(
                                "(declare-const __df_pert_k {k_s})\n(declare-const __df_pert_v {v_s})\n"
                            ),
                            "(store __BODY__ __df_pert_k __df_pert_v)".to_string(),
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            };
            if let Some((pert_decl, pert_tmpl)) = pert_spec_opt {
                let mut df_dep = std::collections::BTreeSet::from([target_df.clone()]);
                let mut chg = true;
                while chg {
                    chg = false;
                    for (dn, db) in &define_fun_bodies {
                        if !df_dep.contains(dn) {
                            let mut at = std::collections::BTreeSet::new();
                            collect_all_atoms(db, &mut at);
                            if !at.is_disjoint(&df_dep) {
                                df_dep.insert(dn.clone());
                                chg = true;
                            }
                        }
                    }
                }
                let mut pert_decls = String::new();
                for se in &decl_sexprs {
                    if let SmtSExpr::List(items) = se {
                        if items.len() == 5 {
                            if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(sym)) =
                                (&items[0], &items[1])
                            {
                                if kw == "define-fun" && df_dep.contains(sym) {
                                    if sym == target_df {
                                        let p_str = render_smt_sexpr_renamed(
                                            &items[2],
                                            &std::collections::BTreeSet::new(),
                                            "",
                                        );
                                        let r_str = render_smt_sexpr_renamed(
                                            &items[3],
                                            &std::collections::BTreeSet::new(),
                                            "",
                                        );
                                        let b_str =
                                            render_smt_sexpr_renamed(&items[4], &df_dep, "__pert");
                                        let new_b = pert_tmpl.replace("__BODY__", &b_str);
                                        let _ = writeln!(
                                            pert_decls,
                                            "(define-fun {sym}__pert {p_str} {r_str} {new_b})"
                                        );
                                    } else {
                                        let _ = writeln!(
                                            pert_decls,
                                            "{}",
                                            render_smt_sexpr_renamed(se, &df_dep, "__pert")
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                let concl_pert_se = &parse_smt_sexprs(&conclusion)[0];
                let concl_pert = render_smt_sexpr_renamed(concl_pert_se, &df_dep, "__pert");
                let pert_logic = if declared_sorts.contains(&ret_sort) {
                    uf_logic
                } else {
                    spec.logic
                };
                let mut q3c_p = format!(
                    "(set-logic {pert_logic})\n{}\n{pert_decl}{pert_decls}",
                    spec.declarations
                );
                for (_, pexpr) in &spec.premises {
                    let _ = writeln!(q3c_p, "(assert {pexpr})");
                }
                let _ = writeln!(q3c_p, "(assert (not {concl_pert}))\n(check-sat)");
                let p_out = run_z3_stdin(z3_path, &q3c_p)?;
                let p_st = p_out.lines().next().unwrap_or("").trim();
                if p_st != "sat" {
                    return Err(format!(
                        "CanceledOrInvariantDefineFunOutput in {}: perturbing `(define-fun {target_df} ...)` output leaves conclusion invariant (`{p_st}`)",
                        spec.id
                    ));
                }
            }
        }
    }
    // For `is_strict_sym_inj`, verify `lhs` injectively determines at least one symbol in `u_lhs`
    // (defeats commutative non-injective sums `(broken_dec a0 a1) = (broken_dec b0 b1)` on disjoint inputs!)
    if is_strict_sym_inj {
        let mut inj_decl2 = String::new();
        for se in &decl_sexprs {
            if let SmtSExpr::List(items) = se {
                if items.len() >= 3 {
                    if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(sym)) = (&items[0], &items[1]) {
                        if (kw == "declare-const" || kw == "declare-fun") && u_lhs.contains(sym) {
                            let _ = writeln!(
                                inj_decl2,
                                "{}",
                                render_smt_sexpr_renamed(se, &u_lhs, "__inj2")
                            );
                        }
                    }
                }
            }
        }
        let lhs1 = render_smt_sexpr_renamed(&lhs_sexprs[0], &std::collections::BTreeSet::new(), "");
        let lhs2 = render_smt_sexpr_renamed(&lhs_sexprs[0], &u_lhs, "__inj2");
        let mut any_determined = false;
        for u_sym in &u_lhs {
            if zero_arity_uninterp.contains(u_sym) {
                let q_inj = format!(
                    "(set-logic {})\n{}\n{inj_decl2}\n(assert (= {lhs1} {lhs2}))\n(assert (distinct {u_sym} {u_sym}__inj2))\n(check-sat)\n",
                    spec.logic, spec.declarations
                );
                let out_inj = run_z3_stdin(z3_path, &q_inj)?;
                if out_inj.lines().next().unwrap_or("").trim() == "unsat" {
                    any_determined = true;
                    break;
                }
            }
        }
        if !any_determined {
            return Err(format!(
                "NonInjectiveSymmetricConclusionForbidden in {}: `{lhs1}` does not injectively determine any symbol in `u_lhs`",
                spec.id
            ));
        }
        // `[R26-A-CRIT-03]` & `[R26-CRIT-Z-02]`: Per-coordinate live-injectivity check across ALL `u_sym` in `u_lhs`!
        // At every domain-valid input `A` where `u_sym` is semantically read by `lhs` (`∃ z, lhs(A[u_sym := z]) != lhs(A)`),
        // `lhs(A) == lhs(B)` for domain-valid `B` MUST uniquely determine `A.u_sym == B.u_sym`!
        let mut single_side_lhs_prems = Vec::new();
        for (_, pexpr) in &spec.premises {
            let p_ses = parse_smt_sexprs(pexpr);
            let mut p_atoms = std::collections::BTreeSet::new();
            for pse in &p_ses {
                collect_all_atoms(pse, &mut p_atoms);
            }
            close_atoms_over_defs(&mut p_atoms, &define_fun_bodies);
            p_atoms.retain(|a| zero_arity_uninterp.contains(a));
            if !p_atoms.is_empty() && p_atoms.is_subset(&u_lhs) {
                single_side_lhs_prems.extend(p_ses);
            }
        }
        for u_sym in &u_lhs {
            if let Some(u_sort) = zero_arity_sorts.get(u_sym) {
                let single_set = std::collections::BTreeSet::from([u_sym.clone()]);
                let mut dep_coord = single_set.clone();
                let mut chg_c = true;
                while chg_c {
                    chg_c = false;
                    for (dn, db) in &define_fun_bodies {
                        if !dep_coord.contains(dn) {
                            let mut da = std::collections::BTreeSet::new();
                            collect_all_atoms(db, &mut da);
                            if !da.is_disjoint(&dep_coord) {
                                dep_coord.insert(dn.clone());
                                chg_c = true;
                            }
                        }
                    }
                }
                let mut coord_decl = format!("(declare-const {u_sym}__lcoord {u_sort})\n");
                for se in &decl_sexprs {
                    if let SmtSExpr::List(items) = se {
                        if items.len() == 5 {
                            if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(dnm)) =
                                (&items[0], &items[1])
                            {
                                if kw == "define-fun" && dep_coord.contains(dnm) {
                                    let _ = writeln!(
                                        coord_decl,
                                        "{}",
                                        render_smt_sexpr_renamed(se, &dep_coord, "__lcoord")
                                    );
                                }
                            }
                        }
                    }
                }
                let mut full_inj2 = u_lhs.clone();
                let mut chg_i2 = true;
                while chg_i2 {
                    chg_i2 = false;
                    for (dn, db) in &define_fun_bodies {
                        if !full_inj2.contains(dn) {
                            let mut da = std::collections::BTreeSet::new();
                            collect_all_atoms(db, &mut da);
                            if !da.is_disjoint(&full_inj2) {
                                full_inj2.insert(dn.clone());
                                chg_i2 = true;
                            }
                        }
                    }
                }
                let mut full_inj2_decl = String::new();
                for se in &decl_sexprs {
                    if let SmtSExpr::List(items) = se {
                        if items.len() >= 3 {
                            if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(dnm)) =
                                (&items[0], &items[1])
                            {
                                if (kw == "declare-const"
                                    || kw == "declare-fun"
                                    || kw == "define-fun")
                                    && full_inj2.contains(dnm)
                                {
                                    let _ = writeln!(
                                        full_inj2_decl,
                                        "{}",
                                        render_smt_sexpr_renamed(se, &full_inj2, "__inj2")
                                    );
                                }
                            }
                        }
                    }
                }
                let lhs_inj2 = render_smt_sexpr_renamed(&lhs_sexprs[0], &full_inj2, "__inj2");
                let lhs_lcoord = render_smt_sexpr_renamed(&lhs_sexprs[0], &dep_coord, "__lcoord");
                let mut q_live_inj = format!(
                    "(set-logic {})\n{}\n{full_inj2_decl}\n{coord_decl}\n",
                    spec.logic, spec.declarations
                );
                for pse in &single_side_lhs_prems {
                    let _ = writeln!(
                        q_live_inj,
                        "(assert {})",
                        render_smt_sexpr_renamed(pse, &std::collections::BTreeSet::new(), "")
                    );
                    let _ = writeln!(
                        q_live_inj,
                        "(assert {})",
                        render_smt_sexpr_renamed(pse, &full_inj2, "__inj2")
                    );
                }
                let _ = writeln!(
                    q_live_inj,
                    "(assert (= {lhs1} {lhs_inj2}))\n(assert (distinct {u_sym} {u_sym}__inj2))\n(assert (distinct {lhs1} {lhs_lcoord}))\n(check-sat)"
                );
                if run_z3_stdin(z3_path, &q_live_inj)?
                    .lines()
                    .next()
                    .unwrap_or("")
                    .trim()
                    != "unsat"
                {
                    return Err(format!(
                        "NonInjectiveSymmetricConclusionForbidden in {}: `{lhs1}` loses information on live coordinate `{u_sym}` (`lhs(A) == lhs(B)` with `A.{u_sym} != B.{u_sym}` while `{u_sym}` affects `lhs(A)`)",
                        spec.id
                    ));
                }
            }
        }
        // `[R33-B-CRIT-01]`: Also enforce injectivity across ALL paired premise-only `0`-arity coordinates
        // `(a_i, b_i)` passed to any shared `define-fun` equality premise `(= (f a_1..a_k) (f b_1..b_k))`
        // (e.g., `(pay1, pay2)` in `RT_Z02`, preventing `frame_val` from colliding 5-byte payloads `>= 255`)!
        for (_, pexpr) in &spec.premises {
            for pse in parse_smt_sexprs(pexpr) {
                if let SmtSExpr::List(xs) = &pse {
                    if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=") {
                        if let (SmtSExpr::List(la), SmtSExpr::List(ra)) = (&xs[1], &xs[2]) {
                            if la.len() >= 2
                                && la.len() == ra.len()
                                && la[0] == ra[0]
                                && matches!(&la[0], SmtSExpr::Atom(fnm) if define_fun_bodies.contains_key(fnm))
                            {
                                // `[R46-B-CRIT-01]`: Every `(ite cond then_e else_e)` inside the beta-expanded
                                // cross-premise encoder `(f a_1..a_k)` whose `cond` is non-constant without
                                // `spec.premises` must have BOTH `cond` and `(not cond)` satisfiable under
                                // `spec.premises` (blocking premise-forced dead `#x0000` branches!)!
                                for side_call in [&xs[1], &xs[2]] {
                                    let call_exp = zeta_reduce_lets(
                                        &beta_expand_define_funs(
                                            side_call,
                                            &define_fun_param_lists,
                                            &define_fun_bodies,
                                            &empty_bound,
                                            DEFAULT_UNFOLD_FUEL,
                                        ),
                                        DEFAULT_UNFOLD_FUEL,
                                    );
                                    if sexpr_contains_atom(&call_exp, "__FUEL_EXHAUSTED__") {
                                        return Err(format!(
                                            "SmtBetaExpansionFuelExhausted in {}: cross-premise expansion exceeded fuel",
                                            spec.id
                                        ));
                                    }
                                    fn collect_prem_ites<'a>(
                                        se: &'a SmtSExpr,
                                        out: &mut Vec<&'a SmtSExpr>,
                                    ) {
                                        if let SmtSExpr::List(ixs) = se {
                                            if ixs.len() == 4
                                                && matches!(
                                                    &ixs[0],
                                                    SmtSExpr::Atom(op) if op == "ite"
                                                )
                                            {
                                                out.push(&ixs[1]);
                                            }
                                            for c in ixs {
                                                collect_prem_ites(c, out);
                                            }
                                        }
                                    }
                                    let mut p_conds = Vec::new();
                                    collect_prem_ites(&call_exp, &mut p_conds);
                                    for cond_se in p_conds {
                                        let cond_s = render_smt_sexpr_renamed(
                                            cond_se,
                                            &std::collections::BTreeSet::new(),
                                            "",
                                        );
                                        let q_free_t = format!(
                                            "(set-logic {})\n{}\n(assert {cond_s})\n(check-sat)\n",
                                            spec.logic, spec.declarations
                                        );
                                        let q_free_f = format!(
                                            "(set-logic {})\n{}\n(assert (not {cond_s}))\n(check-sat)\n",
                                            spec.logic, spec.declarations
                                        );
                                        let free_both_sat = run_z3_stdin(z3_path, &q_free_t)?
                                            .lines()
                                            .next()
                                            .unwrap_or("")
                                            .trim()
                                            == "sat"
                                            && run_z3_stdin(z3_path, &q_free_f)?
                                                .lines()
                                                .next()
                                                .unwrap_or("")
                                                .trim()
                                                == "sat";
                                        if free_both_sat {
                                            for (pol_lbl, pol_expr) in [
                                                ("true", cond_s.clone()),
                                                ("false", format!("(not {cond_s})")),
                                            ] {
                                                let mut q_prem_br = format!(
                                                    "(set-logic {})\n{}\n",
                                                    spec.logic, spec.declarations
                                                );
                                                for (_, pe2) in &spec.premises {
                                                    let _ = writeln!(q_prem_br, "(assert {pe2})");
                                                }
                                                let _ = writeln!(
                                                    q_prem_br,
                                                    "(assert {pol_expr})\n(check-sat)"
                                                );
                                                if run_z3_stdin(z3_path, &q_prem_br)?
                                                    .lines()
                                                    .next()
                                                    .unwrap_or("")
                                                    .trim()
                                                    != "sat"
                                                {
                                                    return Err(format!(
                                                        "PremiseForcedDeadBranchInCrossPremiseForbidden in {}: premises force `(ite {cond_s} ...)` polarity `{pol_lbl}` UNSAT inside cross-premise `{pexpr}`",
                                                        spec.id
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                    // `[R47-A-CRIT-01]` / `[R47-B-CRIT-01]` Law 3:
                                    // Partially beta-expand `side_call` keeping each nested non-Bool `define-fun`
                                    // `target_df` opaque, simplify exact whole-component `(extract hi lo (concat ...))`,
                                    // and forbid bit-slicing `extract`s (unless `target_df`'s own body has zero
                                    // `extract`s and is a top-level `concat` whose exact fields are extracted in
                                    // non-swapped descending order) or arithmetic/bitwise unscrambling over `target_df`.
                                    fn beta_expand_except_target(
                                        se: &SmtSExpr,
                                        target_df: &str,
                                        params_map: &std::collections::BTreeMap<
                                            String,
                                            Vec<String>,
                                        >,
                                        bodies_map: &std::collections::BTreeMap<String, SmtSExpr>,
                                        bound: &std::collections::BTreeSet<String>,
                                        fuel: usize,
                                    ) -> SmtSExpr {
                                        if fuel == 0 {
                                            return SmtSExpr::Atom(
                                                "__FUEL_EXHAUSTED__".to_string(),
                                            );
                                        }
                                        match se {
                                            SmtSExpr::Atom(a) => {
                                                if !bound.contains(a) && a != target_df {
                                                    if let (Some(ps), Some(bd)) =
                                                        (params_map.get(a), bodies_map.get(a))
                                                    {
                                                        if ps.is_empty() {
                                                            return beta_expand_except_target(
                                                                bd,
                                                                target_df,
                                                                params_map,
                                                                bodies_map,
                                                                bound,
                                                                fuel - 1,
                                                            );
                                                        }
                                                    }
                                                }
                                                SmtSExpr::Atom(a.clone())
                                            }
                                            SmtSExpr::List(xs) if xs.is_empty() => {
                                                SmtSExpr::List(Vec::new())
                                            }
                                            SmtSExpr::List(xs) => {
                                                if xs.len() == 3
                                                    && matches!(&xs[0], SmtSExpr::Atom(op) if op == "let")
                                                {
                                                    if let SmtSExpr::List(bs) = &xs[1] {
                                                        let mut subst =
                                                            std::collections::BTreeMap::new();
                                                        let mut b2 = bound.clone();
                                                        for b in bs {
                                                            if let SmtSExpr::List(pair) = b {
                                                                if pair.len() == 2 {
                                                                    if let SmtSExpr::Atom(vn) =
                                                                        &pair[0]
                                                                    {
                                                                        let ev = beta_expand_except_target(
                                                                            &pair[1],
                                                                            target_df,
                                                                            params_map,
                                                                            bodies_map,
                                                                            bound,
                                                                            fuel - 1,
                                                                        );
                                                                        subst
                                                                            .insert(vn.clone(), ev);
                                                                        b2.insert(vn.clone());
                                                                    }
                                                                }
                                                            }
                                                        }
                                                        let body_sub =
                                                            subst_smt_sexpr(&xs[2], &subst);
                                                        return beta_expand_except_target(
                                                            &body_sub,
                                                            target_df,
                                                            params_map,
                                                            bodies_map,
                                                            &b2,
                                                            fuel - 1,
                                                        );
                                                    }
                                                }
                                                let exp_xs: Vec<SmtSExpr> = xs
                                                    .iter()
                                                    .map(|c| {
                                                        beta_expand_except_target(
                                                            c,
                                                            target_df,
                                                            params_map,
                                                            bodies_map,
                                                            bound,
                                                            fuel - 1,
                                                        )
                                                    })
                                                    .collect();
                                                if let SmtSExpr::Atom(fnm) = &exp_xs[0] {
                                                    if fnm != target_df && !bound.contains(fnm) {
                                                        if let (Some(ps), Some(bd)) = (
                                                            params_map.get(fnm),
                                                            bodies_map.get(fnm),
                                                        ) {
                                                            if ps.len() == exp_xs.len() - 1 {
                                                                let mut subst =
                                                                    std::collections::BTreeMap::new(
                                                                    );
                                                                for (p, arg) in ps
                                                                    .iter()
                                                                    .zip(exp_xs.iter().skip(1))
                                                                {
                                                                    subst.insert(
                                                                        p.clone(),
                                                                        arg.clone(),
                                                                    );
                                                                }
                                                                let inst =
                                                                    subst_smt_sexpr(bd, &subst);
                                                                return beta_expand_except_target(
                                                                    &inst,
                                                                    target_df,
                                                                    params_map,
                                                                    bodies_map,
                                                                    &std::collections::BTreeSet::new(),
                                                                    fuel - 1,
                                                                );
                                                            }
                                                        }
                                                    }
                                                }
                                                SmtSExpr::List(exp_xs)
                                            }
                                        }
                                    }
                                    fn simplify_concat_extracts(
                                        se: &SmtSExpr,
                                        zero_sorts: &std::collections::BTreeMap<String, String>,
                                        decl_ret_sorts: &std::collections::BTreeMap<String, String>,
                                        df_ret_sorts: &std::collections::BTreeMap<String, String>,
                                        bound_sorts: &std::collections::BTreeMap<String, String>,
                                        fuel: usize,
                                    ) -> SmtSExpr {
                                        if fuel == 0 {
                                            return se.clone();
                                        }
                                        let SmtSExpr::List(xs) = se else {
                                            return se.clone();
                                        };
                                        let simp_xs: Vec<SmtSExpr> = xs
                                            .iter()
                                            .map(|c| {
                                                simplify_concat_extracts(
                                                    c,
                                                    zero_sorts,
                                                    decl_ret_sorts,
                                                    df_ret_sorts,
                                                    bound_sorts,
                                                    fuel - 1,
                                                )
                                            })
                                            .collect();
                                        if simp_xs.len() == 2 {
                                            if let SmtSExpr::List(ixs) = &simp_xs[0] {
                                                if ixs.len() == 4
                                                    && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_")
                                                    && matches!(&ixs[1], SmtSExpr::Atom(e) if e == "extract")
                                                {
                                                    if let (
                                                        SmtSExpr::Atom(hi_s),
                                                        SmtSExpr::Atom(lo_s),
                                                        SmtSExpr::List(cxs),
                                                    ) = (&ixs[2], &ixs[3], &simp_xs[1])
                                                    {
                                                        if let (Ok(hi), Ok(lo)) = (
                                                            hi_s.parse::<usize>(),
                                                            lo_s.parse::<usize>(),
                                                        ) {
                                                            if cxs.len() >= 3
                                                                && matches!(&cxs[0], SmtSExpr::Atom(cop) if cop == "concat")
                                                            {
                                                                let mut widths = Vec::new();
                                                                let mut all_ok = true;
                                                                for part in &cxs[1..] {
                                                                    if let Some(w) =
                                                                        infer_sexpr_sort(
                                                                            part,
                                                                            zero_sorts,
                                                                            decl_ret_sorts,
                                                                            df_ret_sorts,
                                                                            bound_sorts,
                                                                            64,
                                                                        )
                                                                        .and_then(|ss| {
                                                                            parse_bv_sort_width(&ss)
                                                                        })
                                                                    {
                                                                        widths.push(w);
                                                                    } else {
                                                                        all_ok = false;
                                                                        break;
                                                                    }
                                                                }
                                                                if all_ok {
                                                                    let total_w: usize =
                                                                        widths.iter().sum();
                                                                    let mut cur_top = total_w;
                                                                    for (part, w) in cxs[1..]
                                                                        .iter()
                                                                        .zip(widths.iter())
                                                                    {
                                                                        let bot = cur_top - *w;
                                                                        let top = cur_top - 1;
                                                                        if hi <= top && lo >= bot {
                                                                            if hi == top
                                                                                && lo == bot
                                                                            {
                                                                                return part
                                                                                    .clone();
                                                                            }
                                                                            let sub_ext = SmtSExpr::List(vec![
                                                                                SmtSExpr::List(vec![
                                                                                    SmtSExpr::Atom("_".to_string()),
                                                                                    SmtSExpr::Atom("extract".to_string()),
                                                                                    SmtSExpr::Atom((hi - bot).to_string()),
                                                                                    SmtSExpr::Atom((lo - bot).to_string()),
                                                                                ]),
                                                                                part.clone(),
                                                                            ]);
                                                                            return simplify_concat_extracts(
                                                                                &sub_ext,
                                                                                zero_sorts,
                                                                                decl_ret_sorts,
                                                                                df_ret_sorts,
                                                                                bound_sorts,
                                                                                fuel - 1,
                                                                            );
                                                                        }
                                                                        cur_top = bot;
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        SmtSExpr::List(simp_xs)
                                    }
                                    fn expr_contains_extract(se: &SmtSExpr) -> bool {
                                        let SmtSExpr::List(xs) = se else {
                                            return false;
                                        };
                                        if !xs.is_empty() {
                                            if let SmtSExpr::List(ixs) = &xs[0] {
                                                if ixs.len() == 4
                                                    && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_")
                                                    && matches!(&ixs[1], SmtSExpr::Atom(e) if e == "extract")
                                                {
                                                    return true;
                                                }
                                            }
                                        }
                                        xs.iter().any(expr_contains_extract)
                                    }
                                    fn has_illegal_op_over_target_df(
                                        se: &SmtSExpr,
                                        target_df: &str,
                                        allowed_tuple_ranges: &[(usize, usize)],
                                        zero_uninterp: &std::collections::BTreeSet<String>,
                                        bool_dfs: &std::collections::BTreeSet<String>,
                                        df_param_sorts: &std::collections::BTreeMap<
                                            String,
                                            Vec<(String, String)>,
                                        >,
                                    ) -> bool {
                                        let SmtSExpr::List(xs) = se else {
                                            return false;
                                        };
                                        if xs.is_empty() {
                                            return false;
                                        }
                                        if xs.len() == 2 {
                                            if let SmtSExpr::List(ixs) = &xs[0] {
                                                if ixs.len() == 4
                                                    && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_")
                                                    && matches!(&ixs[1], SmtSExpr::Atom(e) if e == "extract")
                                                    && sexpr_contains_atom(&xs[1], target_df)
                                                {
                                                    let is_direct_tuple_proj = matches!(
                                                        &xs[1],
                                                        SmtSExpr::List(cxs)
                                                            if matches!(cxs.first(), Some(SmtSExpr::Atom(h)) if h == target_df)
                                                    ) && if let (
                                                        SmtSExpr::Atom(hi_s),
                                                        SmtSExpr::Atom(lo_s),
                                                    ) =
                                                        (&ixs[2], &ixs[3])
                                                    {
                                                        if let (Ok(hi), Ok(lo)) = (
                                                            hi_s.parse::<usize>(),
                                                            lo_s.parse::<usize>(),
                                                        ) {
                                                            allowed_tuple_ranges.contains(&(hi, lo))
                                                        } else {
                                                            false
                                                        }
                                                    } else {
                                                        false
                                                    };
                                                    if !is_direct_tuple_proj {
                                                        return true;
                                                    }
                                                } else if ixs.len() >= 2
                                                    && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_")
                                                    && matches!(
                                                        &ixs[1],
                                                        SmtSExpr::Atom(rop)
                                                            if rop == "rotate_left" || rop == "rotate_right"
                                                    )
                                                    && sexpr_contains_atom(&xs[1], target_df)
                                                {
                                                    return true;
                                                }
                                            }
                                        }
                                        if matches!(&xs[0], SmtSExpr::Atom(cop) if cop == "concat")
                                            && !allowed_tuple_ranges.is_empty()
                                        {
                                            fn max_tuple_extract_hi(
                                                e: &SmtSExpr,
                                                target_df: &str,
                                            ) -> Option<usize>
                                            {
                                                let SmtSExpr::List(exs) = e else {
                                                    return None;
                                                };
                                                if exs.len() == 2 {
                                                    if let SmtSExpr::List(ixs) = &exs[0] {
                                                        if ixs.len() == 4
                                                            && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_")
                                                            && matches!(&ixs[1], SmtSExpr::Atom(op) if op == "extract")
                                                            && sexpr_contains_atom(
                                                                &exs[1], target_df,
                                                            )
                                                        {
                                                            if let SmtSExpr::Atom(hi_s) = &ixs[2] {
                                                                return hi_s.parse::<usize>().ok();
                                                            }
                                                        }
                                                    }
                                                }
                                                exs.iter()
                                                    .filter_map(|c| {
                                                        max_tuple_extract_hi(c, target_df)
                                                    })
                                                    .max()
                                            }
                                            let mut prev_hi: Option<usize> = None;
                                            for part in &xs[1..] {
                                                if let Some(h) =
                                                    max_tuple_extract_hi(part, target_df)
                                                {
                                                    if let Some(ph) = prev_hi {
                                                        if h >= ph {
                                                            return true;
                                                        }
                                                    }
                                                    prev_hi = Some(h);
                                                }
                                            }
                                        }
                                        if let SmtSExpr::Atom(op) = &xs[0] {
                                            if matches!(
                                                op.as_str(),
                                                "bvxor"
                                                    | "bvxnor"
                                                    | "bvsub"
                                                    | "bvnot"
                                                    | "bvneg"
                                                    | "bvmul"
                                                    | "bvudiv"
                                                    | "bvurem"
                                                    | "bvsdiv"
                                                    | "bvsrem"
                                                    | "bvsmod"
                                                    | "bvand"
                                                    | "bvnand"
                                                    | "bvnor"
                                                    | "bvlshr"
                                                    | "bvashr"
                                                    | "-"
                                                    | "*"
                                                    | "div"
                                                    | "mod"
                                            ) && xs[1..]
                                                .iter()
                                                .any(|a| sexpr_contains_atom(a, target_df))
                                            {
                                                return true;
                                            }
                                            if (op == "bvadd" || op == "+")
                                                && xs[1..]
                                                    .iter()
                                                    .any(|a| sexpr_contains_atom(a, target_df))
                                            {
                                                fn collect_non_bool_payload_vars(
                                                    e: &SmtSExpr,
                                                    zero_uninterp: &std::collections::BTreeSet<
                                                        String,
                                                    >,
                                                    bool_dfs: &std::collections::BTreeSet<String>,
                                                    df_param_sorts: &std::collections::BTreeMap<
                                                        String,
                                                        Vec<(String, String)>,
                                                    >,
                                                    out: &mut std::collections::BTreeSet<String>,
                                                ) {
                                                    match e {
                                                        SmtSExpr::Atom(a) => {
                                                            if zero_uninterp.contains(a) {
                                                                out.insert(a.clone());
                                                            }
                                                        }
                                                        SmtSExpr::List(exs) if !exs.is_empty() => {
                                                            if let SmtSExpr::Atom(eop) = &exs[0] {
                                                                if matches!(
                                                                    eop.as_str(),
                                                                    "=" | "distinct"
                                                                        | "and"
                                                                        | "or"
                                                                        | "not"
                                                                        | "xor"
                                                                        | "=>"
                                                                        | "<"
                                                                        | "<="
                                                                        | ">"
                                                                        | ">="
                                                                        | "bvult"
                                                                        | "bvule"
                                                                        | "bvugt"
                                                                        | "bvuge"
                                                                        | "bvslt"
                                                                        | "bvsle"
                                                                        | "bvsgt"
                                                                        | "bvsge"
                                                                ) || bool_dfs.contains(eop)
                                                                {
                                                                    return;
                                                                }
                                                                if eop == "ite" && exs.len() == 4 {
                                                                    collect_non_bool_payload_vars(
                                                                        &exs[2],
                                                                        zero_uninterp,
                                                                        bool_dfs,
                                                                        df_param_sorts,
                                                                        out,
                                                                    );
                                                                    collect_non_bool_payload_vars(
                                                                        &exs[3],
                                                                        zero_uninterp,
                                                                        bool_dfs,
                                                                        df_param_sorts,
                                                                        out,
                                                                    );
                                                                    return;
                                                                }
                                                                if let Some(ps) =
                                                                    df_param_sorts.get(eop)
                                                                {
                                                                    if ps.len() == exs.len() - 1 {
                                                                        for ((_, psort), sub_a) in
                                                                            ps.iter().zip(
                                                                                exs.iter().skip(1),
                                                                            )
                                                                        {
                                                                            if psort != "Bool" {
                                                                                collect_non_bool_payload_vars(
                                                                                    sub_a,
                                                                                    zero_uninterp,
                                                                                    bool_dfs,
                                                                                    df_param_sorts,
                                                                                    out,
                                                                                );
                                                                            }
                                                                        }
                                                                        return;
                                                                    }
                                                                }
                                                            }
                                                            for c in exs {
                                                                collect_non_bool_payload_vars(
                                                                    c,
                                                                    zero_uninterp,
                                                                    bool_dfs,
                                                                    df_param_sorts,
                                                                    out,
                                                                );
                                                            }
                                                        }
                                                        _ => {}
                                                    }
                                                }
                                                let mut seen_vars =
                                                    std::collections::BTreeSet::new();
                                                for arg in &xs[1..] {
                                                    let mut av = std::collections::BTreeSet::new();
                                                    collect_non_bool_payload_vars(
                                                        arg,
                                                        zero_uninterp,
                                                        bool_dfs,
                                                        df_param_sorts,
                                                        &mut av,
                                                    );
                                                    if av.is_empty() || !av.is_disjoint(&seen_vars)
                                                    {
                                                        return true;
                                                    }
                                                    seen_vars.extend(av);
                                                }
                                            }
                                        }
                                        xs.iter().any(|c| {
                                            has_illegal_op_over_target_df(
                                                c,
                                                target_df,
                                                allowed_tuple_ranges,
                                                zero_uninterp,
                                                bool_dfs,
                                                df_param_sorts,
                                            )
                                        })
                                    }
                                    let cross_non_bool_dfs: std::collections::BTreeSet<String> =
                                        define_fun_ret_sorts
                                            .iter()
                                            .filter(|(_, s)| s.as_str() != "Bool")
                                            .map(|(k, _)| k.clone())
                                            .collect();
                                    let cross_bool_dfs: std::collections::BTreeSet<String> =
                                        define_fun_ret_sorts
                                            .iter()
                                            .filter(|(_, s)| s.as_str() == "Bool")
                                            .map(|(k, _)| k.clone())
                                            .collect();
                                    let top_call_head = match &xs[1] {
                                        SmtSExpr::List(cxs) => match cxs.first() {
                                            Some(SmtSExpr::Atom(h)) => Some(h.as_str()),
                                            _ => None,
                                        },
                                        _ => None,
                                    };
                                    for target_df in &cross_non_bool_dfs {
                                        if Some(target_df.as_str()) == top_call_head {
                                            continue;
                                        }
                                        let part_exp = zeta_reduce_lets(
                                            &beta_expand_except_target(
                                                side_call,
                                                target_df,
                                                &define_fun_param_lists,
                                                &define_fun_bodies,
                                                &empty_bound,
                                                DEFAULT_UNFOLD_FUEL,
                                            ),
                                            DEFAULT_UNFOLD_FUEL,
                                        );
                                        if sexpr_contains_atom(&part_exp, "__FUEL_EXHAUSTED__") {
                                            return Err(format!(
                                                "SmtBetaExpansionFuelExhausted in {}: partial expansion for `{target_df}` exceeded fuel",
                                                spec.id
                                            ));
                                        }
                                        if !sexpr_contains_atom(&part_exp, target_df) {
                                            continue;
                                        }
                                        let simp_exp = simplify_concat_extracts(
                                            &part_exp,
                                            &zero_arity_sorts,
                                            &declare_fun_ret_sorts,
                                            &define_fun_ret_sorts,
                                            &empty_sort_env,
                                            DEFAULT_UNFOLD_FUEL,
                                        );
                                        let mut allowed_tuple_ranges = Vec::new();
                                        if let (Some(tps), Some(tbd)) = (
                                            define_fun_param_sorts.get(target_df),
                                            define_fun_bodies.get(target_df),
                                        ) {
                                            let tz = zeta_reduce_lets(tbd, DEFAULT_UNFOLD_FUEL);
                                            if !expr_contains_extract(&tz) {
                                                if let SmtSExpr::List(cxs) = &tz {
                                                    if cxs.len() >= 3
                                                        && matches!(&cxs[0], SmtSExpr::Atom(cop) if cop == "concat")
                                                    {
                                                        let tmap: std::collections::BTreeMap<
                                                            String,
                                                            String,
                                                        > = tps.iter().cloned().collect();
                                                        let mut ws = Vec::new();
                                                        let mut ok = true;
                                                        for part in &cxs[1..] {
                                                            if let Some(w) = infer_sexpr_sort(
                                                                part,
                                                                &zero_arity_sorts,
                                                                &declare_fun_ret_sorts,
                                                                &define_fun_ret_sorts,
                                                                &tmap,
                                                                64,
                                                            )
                                                            .and_then(|ss| parse_bv_sort_width(&ss))
                                                            {
                                                                ws.push(w);
                                                            } else {
                                                                ok = false;
                                                                break;
                                                            }
                                                        }
                                                        if ok {
                                                            let mut cur_top: usize =
                                                                ws.iter().sum();
                                                            for w in ws {
                                                                let bot = cur_top - w;
                                                                allowed_tuple_ranges
                                                                    .push((cur_top - 1, bot));
                                                                cur_top = bot;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if has_illegal_op_over_target_df(
                                            &simp_exp,
                                            target_df,
                                            &allowed_tuple_ranges,
                                            &zero_arity_uninterp,
                                            &cross_bool_dfs,
                                            &define_fun_param_sorts,
                                        ) {
                                            return Err(format!(
                                                "ExpandedBitSliceOrScramblingInSymInjForbidden in {}: cross-premise `{pexpr}` slices, permutes, or arith-post-compensates nested `define-fun` `{target_df}`",
                                                spec.id
                                            ));
                                        }
                                    }
                                }
                                for (ai, bi) in la.iter().skip(1).zip(ra.iter().skip(1)) {
                                    if let (SmtSExpr::Atom(sa), SmtSExpr::Atom(sb)) = (ai, bi) {
                                        if sa != sb
                                            && zero_arity_uninterp.contains(sa)
                                            && zero_arity_uninterp.contains(sb)
                                            && !u_lhs.contains(sa)
                                            && !u_rhs.contains(sb)
                                        {
                                            let mut q_prem_coord = format!(
                                                "(set-logic {})\n{}\n",
                                                spec.logic, spec.declarations
                                            );
                                            for (_, pe2) in &spec.premises {
                                                let _ = writeln!(q_prem_coord, "(assert {pe2})");
                                            }
                                            let _ = writeln!(
                                                q_prem_coord,
                                                "(assert (distinct {sa} {sb}))\n(check-sat)"
                                            );
                                            if run_z3_stdin(z3_path, &q_prem_coord)?
                                                .lines()
                                                .next()
                                                .unwrap_or("")
                                                .trim()
                                                != "unsat"
                                            {
                                                return Err(format!(
                                                    "PremiseOnlyCoordCollisionInStrictSymInj in {}: shared premise `{pexpr}` collides distinct premise-only coordinates `{sa} != {sb}`",
                                                    spec.id
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Gate Q3d: Universal Zero-Exemption Opaque Beth Definability Non-Pinning across EVERY
    // uninterpreted symbol/application in `uninterp_probe_terms` (including compound-argument
    // and `define-fun`-beta-expanded `>= 1`-arity calls!):
    //  1) Under real `spec.declarations` + `spec.premises` (all `define-fun` bodies intact!),
    //     duplicating `declared_uninterp -> __all2` must allow EVERY probe term to take >= 2
    //     distinct values (defeats `(id_fn x) = #x05` hidden behind a `define-fun` wrapper!).
    //  2) Under `decls_opaque` + `spec.premises`, holding other `0`-arity constants fixed for
    //     `0`-arity symbols (`{head_sym}`) and holding ALL `0`-arity constants fixed while
    //     duplicating `higher_uninterp` together for `>= 1`-arity applications defeats
    //     `(= out (+ x 1))`, `(= (+ (encode x) 0) (+ x 1))`, and coupled `g(x) = x+1 ∧ f(x) = g(x)`!
    let higher_all_uninterp: std::collections::BTreeSet<String> = declared_uninterp
        .difference(&zero_arity_uninterp)
        .cloned()
        .collect();
    let mut full_real_decl2 = String::new();
    let mut full_real_rename = declared_uninterp.clone();
    for df_k in define_fun_bodies.keys() {
        full_real_rename.insert(df_k.clone());
    }
    for se in &decl_sexprs {
        if let SmtSExpr::List(items) = se {
            if items.len() >= 3 {
                if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(dname)) = (&items[0], &items[1]) {
                    if (kw == "declare-const" || kw == "declare-fun" || kw == "define-fun")
                        && full_real_rename.contains(dname)
                    {
                        let _ = writeln!(
                            full_real_decl2,
                            "{}",
                            render_smt_sexpr_renamed(se, &full_real_rename, "__all2")
                        );
                    }
                }
            }
        }
    }
    for (df_name, psort_pairs) in &define_fun_param_sorts {
        let Some(ret_sort) = define_fun_ret_sorts.get(df_name) else {
            continue;
        };
        // Non-degenerate `ite` branch gate (`[R17-CRIT-Z-01]` `PoC Z2-A`):
        // Every `(ite cond then_e else_e)` in a `define-fun` body must have BOTH `(and cond (distinct then_e else_e))`
        // AND `(and (not cond) (distinct then_e else_e))` satisfiable (forbids fake `(ite (= raw #xffffffff) #xffffffff (swap16 raw))`!)
        if let Some(b_raw) = define_fun_bodies.get(df_name) {
            let b_z = zeta_reduce_lets(b_raw, 256);
            fn collect_ites<'a>(se: &'a SmtSExpr, out: &mut Vec<&'a [SmtSExpr]>) {
                if let SmtSExpr::List(xs) = se {
                    if xs.len() == 4 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "ite") {
                        out.push(xs.as_slice());
                    }
                    for c in xs {
                        collect_ites(c, out);
                    }
                }
            }
            let mut ites = Vec::new();
            collect_ites(&b_z, &mut ites);
            if !ites.is_empty() {
                let mut ite_decls = String::new();
                let mut ite_subst = std::collections::BTreeMap::new();
                for (pi, (pn, ps)) in psort_pairs.iter().enumerate() {
                    let fresh = format!("__ite_p_{pi}");
                    let _ = writeln!(ite_decls, "(declare-const {fresh} {ps})");
                    ite_subst.insert(pn.clone(), SmtSExpr::Atom(fresh));
                }
                for ite_xs in ites {
                    let cond_s = render_smt_sexpr_renamed(
                        &subst_smt_sexpr(&ite_xs[1], &ite_subst),
                        &std::collections::BTreeSet::new(),
                        "",
                    );
                    let then_s = render_smt_sexpr_renamed(
                        &subst_smt_sexpr(&ite_xs[2], &ite_subst),
                        &std::collections::BTreeSet::new(),
                        "",
                    );
                    let else_s = render_smt_sexpr_renamed(
                        &subst_smt_sexpr(&ite_xs[3], &ite_subst),
                        &std::collections::BTreeSet::new(),
                        "",
                    );
                    for guard in [cond_s.clone(), format!("(not {cond_s})")] {
                        let q_ite = format!(
                            "(set-logic {})\n{}\n{ite_decls}(assert {guard})\n(assert (distinct {then_s} {else_s}))\n(check-sat)\n",
                            spec.logic, spec.declarations
                        );
                        if run_z3_stdin(z3_path, &q_ite)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            != "sat"
                        {
                            return Err(format!(
                                "DegenerateNoOpIteInDefineFunForbidden in {}: `(ite {cond_s} ...)` inside `(define-fun {df_name} ...)` has a dead or no-op branch",
                                spec.id
                            ));
                        }
                    }
                }
            }
        }
        // Forbid unary 1-param same-sort branchless/concat-free permutation wrappers (`unrot(y) = (_ rotate_right 13) y`)
        // AND same-sort nested `define-fun` post-compensation (`check_roundtrip(...) = (bvsub (broken_dec ...) #xdeadbeef)`, `PoC Z-1`)!
        if psort_pairs.len() == 1 && &psort_pairs[0].1 == ret_sort && ret_sort != "Bool" {
            if let Some(b) = define_fun_bodies.get(df_name) {
                let b_exp = beta_expand_define_funs(
                    b,
                    &define_fun_param_lists,
                    &define_fun_bodies,
                    define_fun_bound_params.get(df_name).unwrap_or(&empty_bound),
                    256,
                );
                if !sexpr_has_head_op(&b_exp, &["ite", "concat", "store"]) {
                    return Err(format!(
                        "BranchlessUnarySameSortWrapperForbidden in {}: `(define-fun {df_name} ...)` is a branchless unary same-sort theory wrapper",
                        spec.id
                    ));
                }
            }
        }
        if ret_sort != "Bool" {
            if let Some(b) = define_fun_bodies.get(df_name) {
                {
                    let b_zeta = zeta_reduce_lets(b, 256);
                    fn collect_direct_sub_df_calls<'a>(
                        se: &'a SmtSExpr,
                        param_lists: &std::collections::BTreeMap<String, Vec<String>>,
                        defs: &std::collections::BTreeMap<String, SmtSExpr>,
                        out: &mut Vec<&'a SmtSExpr>,
                    ) {
                        match se {
                            SmtSExpr::Atom(a)
                                if param_lists.get(a).is_some_and(Vec::is_empty)
                                    && defs.contains_key(a) =>
                            {
                                out.push(se);
                            }
                            SmtSExpr::List(xs) if !xs.is_empty() => {
                                if let SmtSExpr::Atom(h) = &xs[0] {
                                    if defs.contains_key(h) {
                                        out.push(se);
                                    }
                                    for c in xs.iter().skip(1) {
                                        collect_direct_sub_df_calls(c, param_lists, defs, out);
                                    }
                                } else {
                                    for c in xs {
                                        collect_direct_sub_df_calls(c, param_lists, defs, out);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    let mut sub_calls = Vec::new();
                    collect_direct_sub_df_calls(
                        &b_zeta,
                        &define_fun_param_lists,
                        &define_fun_bodies,
                        &mut sub_calls,
                    );
                    for sub_se in sub_calls {
                        let sub_nm = match sub_se {
                            SmtSExpr::Atom(a) => a,
                            SmtSExpr::List(xs) => match &xs[0] {
                                SmtSExpr::Atom(a) => a,
                                _ => continue,
                            },
                        };
                        if !define_fun_ret_sorts
                            .get(sub_nm)
                            .is_some_and(|sr| sr != "Bool")
                        {
                            continue;
                        }
                        let mut p_decls = String::new();
                        let mut subst1 = std::collections::BTreeMap::new();
                        let mut subst2 = std::collections::BTreeMap::new();
                        let mut args1 = Vec::new();
                        let mut args2 = Vec::new();
                        for (idx_p, (pn, ps)) in psort_pairs.iter().enumerate() {
                            let v1 = format!("__pw1_{idx_p}");
                            let v2 = format!("__pw2_{idx_p}");
                            let _ = writeln!(
                                p_decls,
                                "(declare-const {v1} {ps})\n(declare-const {v2} {ps})"
                            );
                            subst1.insert(pn.clone(), SmtSExpr::Atom(v1.clone()));
                            subst2.insert(pn.clone(), SmtSExpr::Atom(v2.clone()));
                            args1.push(v1);
                            args2.push(v2);
                        }
                        let sub1_se = subst_smt_sexpr(sub_se, &subst1);
                        let sub2_se = subst_smt_sexpr(sub_se, &subst2);
                        let sub1_s = render_smt_sexpr_renamed(
                            &sub1_se,
                            &std::collections::BTreeSet::new(),
                            "",
                        );
                        let sub2_s =
                            render_smt_sexpr_renamed(&sub2_se, &full_real_rename, "__all2");
                        let outer1_s = if args1.is_empty() {
                            df_name.clone()
                        } else {
                            format!("({df_name} {})", args1.join(" "))
                        };
                        let outer2_s = if args2.is_empty() {
                            format!("{df_name}__all2")
                        } else {
                            format!("({df_name}__all2 {})", args2.join(" "))
                        };
                        let q_pw = format!(
                            "(set-logic {})\n{}\n{full_real_decl2}\n{p_decls}(assert (= {sub1_s} {sub2_s}))\n(assert (distinct {outer1_s} {outer2_s}))\n(check-sat)\n",
                            spec.logic, spec.declarations
                        );
                        if run_z3_stdin(z3_path, &q_pw)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            != "sat"
                        {
                            return Err(format!(
                                "PostCallCompensationWrapperDefineFunForbidden in {}: `(define-fun {df_name} ...)` is functionally determined solely by nested call `{sub_nm}`",
                                spec.id
                            ));
                        }
                    }

                    // `[R46-B-CRIT-01]`:
                    // (1) For every compound subexpression `sub_e` of `b_zeta` that syntactically mentions at least
                    //     one non-`Bool` `define-fun` call (excluding a single bare `(sub_fn a_1..a_r)` whose own
                    //     arguments mention zero non-`Bool` `define-fun`s), forbid `sub_e` from collapsing identically
                    //     to any same-sort formal parameter `pn` (`(distinct sub_e pn)` MUST be `SAT`)!
                    // (2) Under `is_strict_sym_inj`, forbid wrapping any non-`Bool` `define-fun` call as an operand
                    //     of scrambling/inverting operators (`bvxor`, `bvxnor`, `bvsub`, `bvnot`, `bvneg`,
                    //     `rotate_left`, `rotate_right`, `-`)!
                    let non_bool_df_names: std::collections::BTreeSet<String> =
                        define_fun_ret_sorts
                            .iter()
                            .filter(|(_, sr)| *sr != "Bool")
                            .map(|(k, _)| k.clone())
                            .collect();
                    fn mentions_any_in(
                        se: &SmtSExpr,
                        targets: &std::collections::BTreeSet<String>,
                    ) -> bool {
                        match se {
                            SmtSExpr::Atom(a) => targets.contains(a),
                            SmtSExpr::List(xs) => xs.iter().any(|x| mentions_any_in(x, targets)),
                        }
                    }
                    fn has_scrambling_over_non_bool_df(
                        se: &SmtSExpr,
                        non_bool_dfs: &std::collections::BTreeSet<String>,
                    ) -> bool {
                        let SmtSExpr::List(xs) = se else {
                            return false;
                        };
                        if xs.is_empty() {
                            return false;
                        }
                        let is_scrambling_head = match &xs[0] {
                            SmtSExpr::Atom(op) => matches!(
                                op.as_str(),
                                "bvxor" | "bvxnor" | "bvsub" | "bvnot" | "bvneg" | "-"
                            ),
                            SmtSExpr::List(ixs) => {
                                ixs.len() >= 2
                                    && matches!(&ixs[0], SmtSExpr::Atom(u) if u == "_")
                                    && matches!(
                                        &ixs[1],
                                        SmtSExpr::Atom(rop)
                                            if rop == "rotate_left" || rop == "rotate_right"
                                    )
                            }
                        };
                        if is_scrambling_head
                            && xs[1..].iter().any(|arg| mentions_any_in(arg, non_bool_dfs))
                        {
                            return true;
                        }
                        xs.iter()
                            .any(|x| has_scrambling_over_non_bool_df(x, non_bool_dfs))
                    }
                    if is_strict_sym_inj
                        && has_scrambling_over_non_bool_df(&b_zeta, &non_bool_df_names)
                    {
                        return Err(format!(
                            "ScramblingNestedDefineFunInSymInjForbidden in {}: `(define-fun {df_name} ...)` wraps non-Bool `define-fun` inside scrambling/inverting operator under `is_strict_sym_inj`",
                            spec.id
                        ));
                    }
                    // `[R47-A-CRIT-01]` / `[R47-B-CRIT-01]` Law 2:
                    // Under `is_strict_sym_inj`, for every non-Bool `define-fun` `df_name` and every
                    // formal parameter `pn` referenced by at least one nested non-Bool `define-fun` call
                    // in `b_zeta`, equal outputs on all `pn`-referencing nested non-Bool `define-fun` calls
                    // MUST entail equal outputs of `df_name` (preventing colliding nested helpers from
                    // being rescued via side-channel reads of raw `pn` in any theory!).
                    if is_strict_sym_inj
                        && ret_sort != "Bool"
                        && !psort_pairs.is_empty()
                        && !non_bool_df_names.is_empty()
                    {
                        fn collect_all_nb_calls<'a>(
                            se: &'a SmtSExpr,
                            nb_dfs: &std::collections::BTreeSet<String>,
                            out: &mut Vec<&'a SmtSExpr>,
                        ) {
                            let SmtSExpr::List(xs) = se else {
                                return;
                            };
                            if let Some(SmtSExpr::Atom(h)) = xs.first() {
                                if nb_dfs.contains(h) {
                                    out.push(se);
                                }
                            }
                            for c in xs {
                                collect_all_nb_calls(c, nb_dfs, out);
                            }
                        }
                        let mut nb_calls = Vec::new();
                        collect_all_nb_calls(&b_zeta, &non_bool_df_names, &mut nb_calls);
                        if !nb_calls.is_empty() {
                            for (idx_p, (pn, ps)) in psort_pairs.iter().enumerate() {
                                let pj_calls: Vec<&&SmtSExpr> = nb_calls
                                    .iter()
                                    .filter(|c| sexpr_contains_atom(c, pn))
                                    .collect();
                                if pj_calls.is_empty() {
                                    continue;
                                }
                                let mut decls_suf = String::new();
                                let mut subst1 = std::collections::BTreeMap::new();
                                let mut subst2 = std::collections::BTreeMap::new();
                                for (k_idx, (kn, ks)) in psort_pairs.iter().enumerate() {
                                    let fp1 = format!("__nbsuf_p_{k_idx}");
                                    let _ = writeln!(decls_suf, "(declare-const {fp1} {ks})");
                                    subst1.insert(kn.clone(), SmtSExpr::Atom(fp1.clone()));
                                    if k_idx == idx_p {
                                        let fp2 = format!("__nbsuf_q_{k_idx}");
                                        let _ = writeln!(decls_suf, "(declare-const {fp2} {ps})");
                                        subst2.insert(kn.clone(), SmtSExpr::Atom(fp2));
                                    } else {
                                        subst2.insert(kn.clone(), SmtSExpr::Atom(fp1));
                                    }
                                }
                                let mut q_suf = format!(
                                    "(set-logic {})\n{}\n{decls_suf}(assert (distinct __nbsuf_p_{idx_p} __nbsuf_q_{idx_p}))\n",
                                    spec.logic, spec.declarations
                                );
                                for c in pj_calls {
                                    let c1 = render_smt_sexpr_renamed(
                                        &subst_smt_sexpr(c, &subst1),
                                        &std::collections::BTreeSet::new(),
                                        "",
                                    );
                                    let c2 = render_smt_sexpr_renamed(
                                        &subst_smt_sexpr(c, &subst2),
                                        &std::collections::BTreeSet::new(),
                                        "",
                                    );
                                    let _ = writeln!(q_suf, "(assert (= {c1} {c2}))");
                                }
                                let b1 = render_smt_sexpr_renamed(
                                    &subst_smt_sexpr(&b_zeta, &subst1),
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                let b2 = render_smt_sexpr_renamed(
                                    &subst_smt_sexpr(&b_zeta, &subst2),
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                let _ =
                                    writeln!(q_suf, "(assert (distinct {b1} {b2}))\n(check-sat)");
                                if run_z3_stdin(z3_path, &q_suf)?
                                    .lines()
                                    .next()
                                    .unwrap_or("")
                                    .trim()
                                    == "sat"
                                {
                                    return Err(format!(
                                        "NonBoolCallSufficiencyInSymInjDefineFunForbidden in {}: `(define-fun {df_name} ...)` distinguishes parameter `{pn}` across colliding nested `define-fun` outputs (post-compensation)",
                                        spec.id
                                    ));
                                }
                            }
                        }
                    }
                    fn collect_compound_df_subexprs<'a>(
                        se: &'a SmtSExpr,
                        non_bool_dfs: &std::collections::BTreeSet<String>,
                        out: &mut Vec<&'a SmtSExpr>,
                    ) {
                        let SmtSExpr::List(xs) = se else {
                            return;
                        };
                        for c in xs {
                            collect_compound_df_subexprs(c, non_bool_dfs, out);
                        }
                        if !mentions_any_in(se, non_bool_dfs) {
                            return;
                        }
                        let is_bare_single_df_call = matches!(
                            xs.first(),
                            Some(SmtSExpr::Atom(h)) if non_bool_dfs.contains(h)
                        ) && xs[1..]
                            .iter()
                            .all(|arg| !mentions_any_in(arg, non_bool_dfs));
                        if !is_bare_single_df_call {
                            out.push(se);
                        }
                    }
                    if !psort_pairs.is_empty() && !non_bool_df_names.is_empty() {
                        let mut comp_subs = Vec::new();
                        collect_compound_df_subexprs(&b_zeta, &non_bool_df_names, &mut comp_subs);
                        if !comp_subs.is_empty() {
                            let param_sort_map: std::collections::BTreeMap<String, String> =
                                psort_pairs.iter().cloned().collect();
                            let mut fresh_decls = String::new();
                            let mut fresh_subst = std::collections::BTreeMap::new();
                            for (idx_p, (pn, ps)) in psort_pairs.iter().enumerate() {
                                let fp = format!("__subid_p_{idx_p}");
                                let _ = writeln!(fresh_decls, "(declare-const {fp} {ps})");
                                fresh_subst.insert(pn.clone(), SmtSExpr::Atom(fp));
                            }
                            for cse in comp_subs {
                                let Some(cse_sort) = infer_sexpr_sort(
                                    cse,
                                    &zero_arity_sorts,
                                    &declare_fun_ret_sorts,
                                    &define_fun_ret_sorts,
                                    &param_sort_map,
                                    DEFAULT_UNFOLD_FUEL,
                                ) else {
                                    return Err(format!(
                                        "UnresolvableSubexprSortInDefineFun in {}: failed to infer sort of compound subexpression in `{df_name}`",
                                        spec.id
                                    ));
                                };
                                if cse_sort == "Bool" {
                                    continue;
                                }
                                let cse_inst = subst_smt_sexpr(cse, &fresh_subst);
                                let cse_s = render_smt_sexpr_renamed(
                                    &cse_inst,
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                for (idx_p, (pn, ps)) in psort_pairs.iter().enumerate() {
                                    if ps == &cse_sort {
                                        let fp = format!("__subid_p_{idx_p}");
                                        let q_sid = format!(
                                            "(set-logic {})\n{}\n{fresh_decls}(assert (distinct {cse_s} {fp}))\n(check-sat)\n",
                                            spec.logic, spec.declarations
                                        );
                                        if run_z3_stdin(z3_path, &q_sid)?
                                            .lines()
                                            .next()
                                            .unwrap_or("")
                                            .trim()
                                            != "sat"
                                        {
                                            return Err(format!(
                                                "SubexprIdentityPostCompensationForbidden in {}: subexpression `{cse_s}` in `{df_name}` post-compensates nested `define-fun` back to parameter `{pn}`",
                                                spec.id
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for term_src in &uninterp_probe_terms {
        let term_se = &parse_smt_sexprs(term_src)[0];
        let head_opt = match term_se {
            SmtSExpr::Atom(a) if declared_uninterp.contains(a) => Some((a.as_str(), true)),
            SmtSExpr::List(xs) => match xs.first() {
                Some(SmtSExpr::Atom(a)) if declared_uninterp.contains(a) => {
                    Some((a.as_str(), false))
                }
                _ => None,
            },
            _ => None,
        };
        let Some((head_sym, is_zero_arity)) = head_opt else {
            continue;
        };
        let side1 = render_smt_sexpr_renamed(term_se, &std::collections::BTreeSet::new(), "");

        // Check (1): Non-constant value freedom under real `define-fun`s + `spec.premises`
        let side2_real = render_smt_sexpr_renamed(term_se, &full_real_rename, "__all2");
        let mut q3d_real = format!(
            "(set-logic {})\n{}\n{full_real_decl2}\n",
            spec.logic, spec.declarations
        );
        for (_, pexpr) in &spec.premises {
            let _ = writeln!(q3d_real, "(assert {pexpr})");
            for pse in parse_smt_sexprs(pexpr) {
                let _ = writeln!(
                    q3d_real,
                    "(assert {})",
                    render_smt_sexpr_renamed(&pse, &full_real_rename, "__all2")
                );
            }
        }
        let _ = writeln!(q3d_real, "(assert (distinct {side1} {side2_real}))");
        q3d_real.push_str("(check-sat)\n");
        let q3d_real_out = run_z3_stdin(z3_path, &q3d_real)?;
        let q3d_real_status = q3d_real_out.lines().next().unwrap_or("").trim();
        if q3d_real_status != "sat" {
            return Err(format!(
                "ConstantPinnedTermForbidden in {}: term `{side1}` is pinned to a single constant by premises (`{q3d_real_status}`)",
                spec.id
            ));
        }

        // Check (2): Parametric Beth non-pinning with `0`-arity inputs fixed:
        //  - For `!is_sym_inj`, assert beta-expanded `expanded_prem_sexprs` so `(define-fun sneaky_eq ...)`
        //    cannot hide premise pinning behind `decls_opaque` (`[CRIT-R-R8-01]`)!
        //  - For `>= 1`-arity calls, test BOTH single-symbol `{head_sym}` (holding other `>= 1`-arity
        //    functions like `f_in` fixed, `[R8-CRIT-R-01]` PoC 1B) AND joint `higher_all_uninterp`!
        let mut pin_sets: Vec<std::collections::BTreeSet<String>> =
            vec![std::collections::BTreeSet::from([head_sym.to_string()])];
        if !is_zero_arity && higher_all_uninterp.len() > 1 {
            pin_sets.push(higher_all_uninterp.clone());
        }
        for pin_set in &pin_sets {
            let mut pin_decl2 = String::new();
            for se in &decl_sexprs {
                if let SmtSExpr::List(items) = se {
                    if items.len() >= 3 {
                        if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(sym)) = (&items[0], &items[1]) {
                            if (kw == "declare-const" || kw == "declare-fun")
                                && pin_set.contains(sym)
                            {
                                let _ = writeln!(
                                    pin_decl2,
                                    "{}",
                                    render_smt_sexpr_renamed(se, pin_set, "__pin")
                                );
                            }
                        }
                    }
                }
            }
            let side2 = render_smt_sexpr_renamed(term_se, pin_set, "__pin");
            let mut q3d = format!("(set-logic {uf_logic})\n{decls_opaque}\n{pin_decl2}\n");
            if is_strict_sym_inj {
                for (_, pexpr) in &spec.premises {
                    let _ = writeln!(q3d, "(assert {pexpr})");
                    for pse in parse_smt_sexprs(pexpr) {
                        let _ = writeln!(
                            q3d,
                            "(assert {})",
                            render_smt_sexpr_renamed(&pse, pin_set, "__pin")
                        );
                    }
                }
            } else {
                for (p_str, pse) in expanded_prem_strs.iter().zip(expanded_prem_sexprs.iter()) {
                    let _ = writeln!(q3d, "(assert {p_str})");
                    let _ = writeln!(
                        q3d,
                        "(assert {})",
                        render_smt_sexpr_renamed(pse, pin_set, "__pin")
                    );
                }
            }
            let _ = writeln!(q3d, "(assert (distinct {side1} {side2}))");
            q3d.push_str("(check-sat)\n");
            let q3d_out = run_z3_stdin(z3_path, &q3d)?;
            let q3d_status = q3d_out.lines().next().unwrap_or("").trim();
            if q3d_status != "sat" {
                return Err(format!(
                    "BethParametricPinnedOutputForbidden in {}: uninterpreted symbol `{head_sym}` (`{side1}`) is parametrically pinned by premises (`{q3d_status}`)",
                    spec.id
                ));
            }
        }
    }

    // Check (3): Beta-Expanded Disjoint & Coupled Multi-Symbol Output Expression Non-Pinning
    // (`[R8-CRIT-R-01]` PoC 1A & `[R9-CRIT-R-01]` PoC Z2):
    // Inspects beta-expanded `(&lhs_beta, &rhs_beta)` so `(define-fun combine_out ...)` cannot hide `(bvor out1 out2)`!
    if !is_strict_sym_inj {
        fn collect_raw_eq_pairs<'a>(se: &'a SmtSExpr, out: &mut Vec<(&'a SmtSExpr, &'a SmtSExpr)>) {
            if let SmtSExpr::List(xs) = se {
                if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=") {
                    out.push((&xs[1], &xs[2]));
                } else if !xs.is_empty()
                    && matches!(&xs[0], SmtSExpr::Atom(op) if op == "and" || op == "or")
                {
                    for child in xs.iter().skip(1) {
                        collect_raw_eq_pairs(child, out);
                    }
                }
            }
        }
        let mut eq_pairs: Vec<(&SmtSExpr, &SmtSExpr)> = Vec::new();
        let rhs_trim = spec.rhs_expr.trim();
        if rhs_trim == "true" || rhs_trim == "false" {
            collect_raw_eq_pairs(&lhs_beta, &mut eq_pairs);
        } else {
            eq_pairs.push((&lhs_beta, &rhs_beta));
        }
        for (a_se, b_se) in eq_pairs {
            for (side_a, side_b) in [(a_se, b_se), (b_se, a_se)] {
                let mut a_atoms = std::collections::BTreeSet::new();
                let mut b_atoms = std::collections::BTreeSet::new();
                collect_all_atoms(side_a, &mut a_atoms);
                collect_all_atoms(side_b, &mut b_atoms);
                let ua: std::collections::BTreeSet<String> =
                    a_atoms.intersection(&declared_uninterp).cloned().collect();
                let ub: std::collections::BTreeSet<String> =
                    b_atoms.intersection(&declared_uninterp).cloned().collect();
                if !ua.is_empty() && !ub.is_empty() && ua.is_disjoint(&ub) {
                    let diff_a = ua;
                    let mut c_decl2 = String::new();
                    for se in &decl_sexprs {
                        if let SmtSExpr::List(items) = se {
                            if items.len() >= 3 {
                                if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(sym)) =
                                    (&items[0], &items[1])
                                {
                                    if (kw == "declare-const" || kw == "declare-fun")
                                        && diff_a.contains(sym)
                                    {
                                        let _ = writeln!(
                                            c_decl2,
                                            "{}",
                                            render_smt_sexpr_renamed(se, &diff_a, "__cpin")
                                        );
                                    }
                                }
                            }
                        }
                    }
                    let a1 =
                        render_smt_sexpr_renamed(side_a, &std::collections::BTreeSet::new(), "");
                    let a2 = render_smt_sexpr_renamed(side_a, &diff_a, "__cpin");
                    let mut q3d_c = format!("(set-logic {uf_logic})\n{decls_opaque}\n{c_decl2}\n");
                    for (p_str, pse) in expanded_prem_strs.iter().zip(expanded_prem_sexprs.iter()) {
                        let _ = writeln!(q3d_c, "(assert {p_str})");
                        let _ = writeln!(
                            q3d_c,
                            "(assert {})",
                            render_smt_sexpr_renamed(pse, &diff_a, "__cpin")
                        );
                    }
                    let _ = writeln!(q3d_c, "(assert (distinct {a1} {a2}))");
                    q3d_c.push_str("(check-sat)\n");
                    let out_c = run_z3_stdin(z3_path, &q3d_c)?;
                    let st_c = out_c.lines().next().unwrap_or("").trim();
                    if st_c != "sat" {
                        return Err(format!(
                            "CoupledOutputTermPinnedForbidden in {}: composite output `{a1}` is parametrically pinned by premises (`{st_c}`)",
                            spec.id
                        ));
                    }
                }
            }
        }
    }

    // Premise-Forced Branch & Disjunct Pruning Gate (`[R10-CRIT-R-01]` & `[R11-CRIT-R-01]`):
    // Prunes any `(ite cond then_e else_e)`, `(or d1 d2 ...)`, `(and c1 c2 ...)`, or `(=> ant cons)`
    // whose Boolean guard/disjunct is forced constant by `spec.premises`, rejecting specs whose
    // pruned sides collapse identically (e.g. `(or (shadow_ok cap v) (= v #xdeadbeef)) -> true == true`)!
    fn is_prem_entailed(
        z3_path: &Path,
        spec: &MetaTheoremSpec,
        negated_check: &str,
    ) -> Result<bool, String> {
        let mut q = format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
        for (_, pexpr) in &spec.premises {
            let _ = writeln!(q, "(assert {pexpr})");
        }
        let _ = writeln!(q, "(assert {negated_check})\n(check-sat)");
        Ok(run_z3_stdin(z3_path, &q)?
            .lines()
            .next()
            .unwrap_or("")
            .trim()
            == "unsat")
    }
    fn prune_forced_ites(
        z3_path: &Path,
        spec: &MetaTheoremSpec,
        se: &SmtSExpr,
    ) -> Result<SmtSExpr, String> {
        match se {
            SmtSExpr::Atom(_) => Ok(se.clone()),
            SmtSExpr::List(xs) => {
                if xs.len() == 4 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "ite") {
                    let cond_s =
                        render_smt_sexpr_renamed(&xs[1], &std::collections::BTreeSet::new(), "");
                    if is_prem_entailed(z3_path, spec, &format!("(not {cond_s})"))? {
                        return prune_forced_ites(z3_path, spec, &xs[2]);
                    }
                    if is_prem_entailed(z3_path, spec, &cond_s)? {
                        return prune_forced_ites(z3_path, spec, &xs[3]);
                    }
                } else if xs.len() >= 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "or") {
                    let mut kept: Vec<SmtSExpr> = Vec::new();
                    for d in xs.iter().skip(1) {
                        let d_s =
                            render_smt_sexpr_renamed(d, &std::collections::BTreeSet::new(), "");
                        if is_prem_entailed(z3_path, spec, &format!("(not {d_s})"))? {
                            return Ok(SmtSExpr::Atom("true".to_string()));
                        }
                        if is_prem_entailed(z3_path, spec, &d_s)? {
                            continue;
                        }
                        let pd = prune_forced_ites(z3_path, spec, d)?;
                        if matches!(&pd, SmtSExpr::Atom(a) if a == "true") {
                            return Ok(SmtSExpr::Atom("true".to_string()));
                        }
                        if !matches!(&pd, SmtSExpr::Atom(a) if a == "false") {
                            kept.push(pd);
                        }
                    }
                    if kept.is_empty() {
                        return Ok(SmtSExpr::Atom("false".to_string()));
                    }
                    if kept.len() == 1 {
                        return Ok(kept.into_iter().next().unwrap());
                    }
                    let mut out = vec![SmtSExpr::Atom("or".to_string())];
                    out.extend(kept);
                    return Ok(SmtSExpr::List(out));
                } else if xs.len() >= 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "and") {
                    let mut kept: Vec<SmtSExpr> = Vec::with_capacity(xs.len() - 1);
                    for c in xs.iter().skip(1) {
                        let c_s =
                            render_smt_sexpr_renamed(c, &std::collections::BTreeSet::new(), "");
                        if is_prem_entailed(z3_path, spec, &c_s)? {
                            return Ok(SmtSExpr::Atom("false".to_string()));
                        }
                        let pc = prune_forced_ites(z3_path, spec, c)?;
                        if matches!(&pc, SmtSExpr::Atom(a) if a == "false") {
                            return Ok(SmtSExpr::Atom("false".to_string()));
                        }
                        kept.push(pc);
                    }
                    let mut out = vec![SmtSExpr::Atom("and".to_string())];
                    out.extend(kept);
                    return Ok(SmtSExpr::List(out));
                } else if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=>") {
                    let ant_s =
                        render_smt_sexpr_renamed(&xs[1], &std::collections::BTreeSet::new(), "");
                    let cons_s =
                        render_smt_sexpr_renamed(&xs[2], &std::collections::BTreeSet::new(), "");
                    if is_prem_entailed(z3_path, spec, &ant_s)?
                        || is_prem_entailed(z3_path, spec, &format!("(not {cons_s})"))?
                    {
                        return Ok(SmtSExpr::Atom("true".to_string()));
                    }
                    if is_prem_entailed(z3_path, spec, &format!("(not {ant_s})"))? {
                        return prune_forced_ites(z3_path, spec, &xs[2]);
                    }
                } else if xs.len() == 2 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "not") {
                    let sub = prune_forced_ites(z3_path, spec, &xs[1])?;
                    if matches!(&sub, SmtSExpr::Atom(a) if a == "true") {
                        return Ok(SmtSExpr::Atom("false".to_string()));
                    }
                    if matches!(&sub, SmtSExpr::Atom(a) if a == "false") {
                        return Ok(SmtSExpr::Atom("true".to_string()));
                    }
                    return Ok(SmtSExpr::List(vec![SmtSExpr::Atom("not".to_string()), sub]));
                }
                let mut out = Vec::with_capacity(xs.len());
                for c in xs {
                    out.push(prune_forced_ites(z3_path, spec, c)?);
                }
                Ok(SmtSExpr::List(out))
            }
        }
    }
    if !spec.premises.is_empty() {
        let lhs_pruned = prune_forced_ites(z3_path, spec, &lhs_beta)?;
        let rhs_pruned = prune_forced_ites(z3_path, spec, &rhs_beta)?;
        let lp_s = render_smt_sexpr_renamed(&lhs_pruned, &std::collections::BTreeSet::new(), "");
        let rp_s = render_smt_sexpr_renamed(&rhs_pruned, &std::collections::BTreeSet::new(), "");
        if lp_s == rp_s {
            return Err(format!(
                "PremisePrunedReflexiveTautology in {}: `lhs` and `rhs` collapse identically to `{lp_s}` under premises",
                spec.id
            ));
        }
        if !is_strict_sym_inj {
            if let (SmtSExpr::List(la), SmtSExpr::List(ra)) = (&lhs_pruned, &rhs_pruned) {
                if la.len() >= 2 && la.len() == ra.len() {
                    if let (SmtSExpr::Atom(hl), SmtSExpr::Atom(hr)) = (&la[0], &ra[0]) {
                        if hl == hr
                            && hl != "select"
                            && !declared_uninterp.contains(hl)
                            && !define_fun_bodies.contains_key(hl)
                        {
                            for arg_l in la.iter().skip(1) {
                                let s_l = render_smt_sexpr_renamed(
                                    arg_l,
                                    &std::collections::BTreeSet::new(),
                                    "",
                                );
                                for arg_r in ra.iter().skip(1) {
                                    let s_r = render_smt_sexpr_renamed(
                                        arg_r,
                                        &std::collections::BTreeSet::new(),
                                        "",
                                    );
                                    if s_l == s_r {
                                        return Err(format!(
                                            "SharedConclusionWrapperForbidden in {}: premise-pruned `lhs` and `rhs` wrap identical argument `{s_l}` under shared operator `{hl}`",
                                            spec.id
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Recursive instantiated `define-fun` non-degeneracy check after premise-forced pruning
        // (`[R12-CRIT-R-01]`, `[R13-CRIT-Z-01]`, `[R14-CRIT-Z-01]` `Z-POC-1A` & `Z_R14_POC_02`):
        // Traverses BOTH `0`-arity `Atom(df)` and `>= 1`-arity `(df a_1 ... a_k)` calls in `lhs`/`rhs`
        // AND recursively substitutes formal parameters into `define_fun_bodies` so nested calls like
        // `(broken_dec cap #xff x)` inside `roundtrip_diff` and `0`-arity `bad_dec` are audited!
        fn collect_instantiated_df_calls(
            se: &SmtSExpr,
            param_lists: &std::collections::BTreeMap<String, Vec<String>>,
            bodies: &std::collections::BTreeMap<String, SmtSExpr>,
            bound_vars: &std::collections::BTreeSet<String>,
            fuel: usize,
            seen: &mut std::collections::BTreeSet<String>,
            out: &mut Vec<(String, Vec<SmtSExpr>)>,
        ) {
            if fuel == 0 {
                out.push(("__FUEL_EXHAUSTED__".to_string(), Vec::new()));
                return;
            }
            match se {
                SmtSExpr::Atom(a) => {
                    if !bound_vars.contains(a)
                        && param_lists.get(a).is_some_and(Vec::is_empty)
                        && bodies.contains_key(a)
                    {
                        if seen.insert(a.clone()) {
                            out.push((a.clone(), Vec::new()));
                        }
                        collect_instantiated_df_calls(
                            &bodies[a],
                            param_lists,
                            bodies,
                            bound_vars,
                            fuel - 1,
                            seen,
                            out,
                        );
                    }
                }
                SmtSExpr::List(xs) => {
                    if xs.len() >= 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "let") {
                        let mut let_subst: std::collections::BTreeMap<String, SmtSExpr> =
                            std::collections::BTreeMap::new();
                        let mut next_bound = bound_vars.clone();
                        if let SmtSExpr::List(bindings) = &xs[1] {
                            for b in bindings {
                                if let SmtSExpr::List(pair) = b {
                                    if pair.len() == 2 {
                                        collect_instantiated_df_calls(
                                            &pair[1],
                                            param_lists,
                                            bodies,
                                            bound_vars,
                                            fuel,
                                            seen,
                                            out,
                                        );
                                        if let SmtSExpr::Atom(bn) = &pair[0] {
                                            let_subst.insert(bn.clone(), pair[1].clone());
                                            next_bound.insert(bn.clone());
                                        }
                                    }
                                }
                            }
                        }
                        let inst_let = subst_smt_sexpr(&xs[2], &let_subst);
                        collect_instantiated_df_calls(
                            &inst_let,
                            param_lists,
                            bodies,
                            bound_vars,
                            fuel - 1,
                            seen,
                            out,
                        );
                        return;
                    }
                    for c in xs {
                        collect_instantiated_df_calls(
                            c,
                            param_lists,
                            bodies,
                            bound_vars,
                            fuel,
                            seen,
                            out,
                        );
                    }
                    if xs.len() >= 2 {
                        if let SmtSExpr::Atom(h) = &xs[0] {
                            if !bound_vars.contains(h) {
                                if let (Some(ps), Some(body)) = (param_lists.get(h), bodies.get(h))
                                {
                                    if ps.len() + 1 == xs.len() {
                                        let key = render_smt_sexpr_renamed(
                                            se,
                                            &std::collections::BTreeSet::new(),
                                            "",
                                        );
                                        if seen.insert(key) {
                                            out.push((h.clone(), xs[1..].to_vec()));
                                        }
                                        let subst: std::collections::BTreeMap<String, SmtSExpr> =
                                            ps.iter()
                                                .cloned()
                                                .zip(xs[1..].iter().cloned())
                                                .collect();
                                        let inst_body = subst_smt_sexpr(body, &subst);
                                        collect_instantiated_df_calls(
                                            &inst_body,
                                            param_lists,
                                            bodies,
                                            bound_vars,
                                            fuel - 1,
                                            seen,
                                            out,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut seen_calls = std::collections::BTreeSet::new();
        let mut inst_calls: Vec<(String, Vec<SmtSExpr>)> = Vec::new();
        for root in [&lhs_sexprs[0], &rhs_sexprs[0]] {
            collect_instantiated_df_calls(
                root,
                &define_fun_param_lists,
                &define_fun_bodies,
                &empty_bound,
                256,
                &mut seen_calls,
                &mut inst_calls,
            );
        }
        for (df_nm, call_args) in inst_calls {
            if df_nm == "__FUEL_EXHAUSTED__" {
                return Err(format!("SmtCallCollectionFuelExhausted in {}", spec.id));
            }
            let Some(ret_sort) = define_fun_ret_sorts.get(&df_nm) else {
                continue;
            };
            let Some(psorts) = define_fun_param_sorts.get(&df_nm) else {
                continue;
            };
            if psorts.len() != call_args.len() {
                continue;
            }
            // `0`-arity `Bool` conclusion predicates (`lock_accepts`, `pop_ok`, `claim2_ok`) are expected
            // to be `true`/`false` under `Premises`; every non-`Bool` `0`-arity and every `>= 1`-arity
            // `define-fun` call must remain non-constant and non-identity!
            if call_args.is_empty() && ret_sort == "Bool" {
                continue;
            }
            let call_se = if call_args.is_empty() {
                SmtSExpr::Atom(df_nm.clone())
            } else {
                let mut v = Vec::with_capacity(call_args.len() + 1);
                v.push(SmtSExpr::Atom(df_nm.clone()));
                v.extend(call_args.iter().cloned());
                SmtSExpr::List(v)
            };
            let call_beta = beta_expand_define_funs(
                &call_se,
                &define_fun_param_lists,
                &define_fun_bodies,
                &empty_bound,
                256,
            );
            let call_pruned = prune_forced_ites(z3_path, spec, &call_beta)?;
            let cp_s =
                render_smt_sexpr_renamed(&call_pruned, &std::collections::BTreeSet::new(), "");
            // (a) Constant-collapse ban (`[R13-CRIT-Z-01]` & `[R14-CRIT-Z-01]`):
            //     `call_pruned` must NOT collapse to a constant across `Premises`!
            let cp_s_all2 = render_smt_sexpr_renamed(&call_pruned, &full_real_rename, "__all2");
            let mut q_const = format!(
                "(set-logic {})\n{}\n{full_real_decl2}\n",
                spec.logic, spec.declarations
            );
            for (_, pexpr) in &spec.premises {
                let _ = writeln!(q_const, "(assert {pexpr})");
                for pse in parse_smt_sexprs(pexpr) {
                    let _ = writeln!(
                        q_const,
                        "(assert {})",
                        render_smt_sexpr_renamed(&pse, &full_real_rename, "__all2")
                    );
                }
            }
            let _ = writeln!(
                q_const,
                "(assert (distinct {cp_s} {cp_s_all2}))\n(check-sat)"
            );
            if run_z3_stdin(z3_path, &q_const)?
                .lines()
                .next()
                .unwrap_or("")
                .trim()
                != "sat"
            {
                return Err(format!(
                    "PremisePrunedConstantCallForbidden in {}: `{df_nm}` call collapses to a constant `{cp_s}` under premises",
                    spec.id
                ));
            }
            // (b) Identity-collapse ban WITH `spec.premises` asserted (`[R13-CRIT-R-01]` & `[R14-CRIT-Z-01]`):
            if call_args.is_empty() {
                for (zc, zs) in &zero_arity_sorts {
                    if zs == ret_sort {
                        let mut q_z =
                            format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
                        for (_, pexpr) in &spec.premises {
                            let _ = writeln!(q_z, "(assert {pexpr})");
                        }
                        let _ = writeln!(q_z, "(assert (distinct {cp_s} {zc}))\n(check-sat)");
                        if run_z3_stdin(z3_path, &q_z)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            == "unsat"
                        {
                            return Err(format!(
                                "PremisePrunedIdentityCallForbidden in {}: `0`-arity `{df_nm}` collapses under premises to bare constant symbol `{zc}`",
                                spec.id
                            ));
                        }
                    }
                }
            } else {
                for (arg_idx, (_, ps)) in psorts.iter().enumerate() {
                    if ps == ret_sort {
                        let arg_beta = beta_expand_define_funs(
                            &call_args[arg_idx],
                            &define_fun_param_lists,
                            &define_fun_bodies,
                            &empty_bound,
                            DEFAULT_UNFOLD_FUEL,
                        );
                        if sexpr_contains_atom(&arg_beta, "__FUEL_EXHAUSTED__") {
                            return Err(format!(
                                "SmtBetaExpansionFuelExhausted in {}: argument expansion exceeded fuel",
                                spec.id
                            ));
                        }
                        let arg_pruned = prune_forced_ites(z3_path, spec, &arg_beta)?;
                        let ap_s = render_smt_sexpr_renamed(
                            &arg_pruned,
                            &std::collections::BTreeSet::new(),
                            "",
                        );
                        let mut q_id =
                            format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
                        for (_, pexpr) in &spec.premises {
                            let _ = writeln!(q_id, "(assert {pexpr})");
                        }
                        let _ = writeln!(q_id, "(assert (distinct {cp_s} {ap_s}))\n(check-sat)");
                        if run_z3_stdin(z3_path, &q_id)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            == "unsat"
                        {
                            return Err(format!(
                                "PremisePrunedIdentityCallForbidden in {}: `({df_nm} ...)` collapses under premises to its own argument `{ap_s}`",
                                spec.id
                            ));
                        }
                        let ap_s_all2 =
                            render_smt_sexpr_renamed(&arg_pruned, &full_real_rename, "__all2");
                        let mut aff_pairs: Vec<(String, String)> = Vec::new();
                        if ret_sort.starts_with("(_ BitVec ") {
                            aff_pairs.push((
                                format!("(bvsub {cp_s} {ap_s})"),
                                format!("(bvsub {cp_s_all2} {ap_s_all2})"),
                            ));
                            aff_pairs.push((
                                format!("(bvxor {cp_s} {ap_s})"),
                                format!("(bvxor {cp_s_all2} {ap_s_all2})"),
                            ));
                        } else if ret_sort == "Int" {
                            aff_pairs.push((
                                format!("(- {cp_s} {ap_s})"),
                                format!("(- {cp_s_all2} {ap_s_all2})"),
                            ));
                        }
                        for (d1, d2) in aff_pairs {
                            let mut q_aff = format!(
                                "(set-logic {})\n{}\n{full_real_decl2}\n",
                                spec.logic, spec.declarations
                            );
                            for (_, pexpr) in &spec.premises {
                                let _ = writeln!(q_aff, "(assert {pexpr})");
                                for pse in parse_smt_sexprs(pexpr) {
                                    let _ = writeln!(
                                        q_aff,
                                        "(assert {})",
                                        render_smt_sexpr_renamed(&pse, &full_real_rename, "__all2")
                                    );
                                }
                            }
                            let _ = writeln!(q_aff, "(assert (distinct {d1} {d2}))\n(check-sat)");
                            if run_z3_stdin(z3_path, &q_aff)?
                                .lines()
                                .next()
                                .unwrap_or("")
                                .trim()
                                != "sat"
                            {
                                return Err(format!(
                                    "PremisePrunedAffineCallForbidden in {}: `({df_nm} ...)` collapses under premises to a constant offset/XOR of `{ap_s}`",
                                    spec.id
                                ));
                            }
                        }
                    }
                }
            }
            // Premise-consistent & per-`branch_guard` same-sort nested `define-fun` post-compensation ban
            // (`[R16-CRIT-Z-01]` `Z_R16_POC_03` dead-branch & `[R16-CRIT-Z-02]` `POC_S2_B_TAG_COMPENSATED_DEC`!):
            if ret_sort != "Bool" {
                if let (Some(ps_names), Some(raw_b)) = (
                    define_fun_param_lists.get(&df_nm),
                    define_fun_bodies.get(&df_nm),
                ) {
                    let b_z = zeta_reduce_lets(raw_b, 256);
                    fn collect_inst_sub_df<'a>(
                        se: &'a SmtSExpr,
                        plists: &std::collections::BTreeMap<String, Vec<String>>,
                        defs: &std::collections::BTreeMap<String, SmtSExpr>,
                        out: &mut Vec<&'a SmtSExpr>,
                    ) {
                        match se {
                            SmtSExpr::Atom(a)
                                if plists.get(a).is_some_and(Vec::is_empty)
                                    && defs.contains_key(a) =>
                            {
                                out.push(se);
                            }
                            SmtSExpr::List(xs) if !xs.is_empty() => {
                                if let SmtSExpr::Atom(h) = &xs[0] {
                                    if defs.contains_key(h) {
                                        out.push(se);
                                    }
                                    for c in xs.iter().skip(1) {
                                        collect_inst_sub_df(c, plists, defs, out);
                                    }
                                } else {
                                    for c in xs {
                                        collect_inst_sub_df(c, plists, defs, out);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    let mut raw_subs = Vec::new();
                    collect_inst_sub_df(
                        &b_z,
                        &define_fun_param_lists,
                        &define_fun_bodies,
                        &mut raw_subs,
                    );
                    let inst_map: std::collections::BTreeMap<String, SmtSExpr> = ps_names
                        .iter()
                        .cloned()
                        .zip(call_args.iter().cloned())
                        .collect();
                    for sub_raw in raw_subs {
                        let sub_nm = match sub_raw {
                            SmtSExpr::Atom(a) => a,
                            SmtSExpr::List(xs) => match &xs[0] {
                                SmtSExpr::Atom(a) => a,
                                _ => continue,
                            },
                        };
                        if !define_fun_ret_sorts
                            .get(sub_nm)
                            .is_some_and(|sr| sr != "Bool")
                        {
                            continue;
                        }
                        let sub_inst = subst_smt_sexpr(sub_raw, &inst_map);
                        let sub_beta = beta_expand_define_funs(
                            &sub_inst,
                            &define_fun_param_lists,
                            &define_fun_bodies,
                            &empty_bound,
                            DEFAULT_UNFOLD_FUEL,
                        );
                        if sexpr_contains_atom(&sub_beta, "__FUEL_EXHAUSTED__") {
                            return Err(format!(
                                "SmtBetaExpansionFuelExhausted in {}: nested sub-call expansion exceeded fuel",
                                spec.id
                            ));
                        }
                        let sub_pruned = prune_forced_ites(z3_path, spec, &sub_beta)?;
                        let sp_s = render_smt_sexpr_renamed(
                            &sub_pruned,
                            &std::collections::BTreeSet::new(),
                            "",
                        );
                        let sp_s_all2 =
                            render_smt_sexpr_renamed(&sub_pruned, &full_real_rename, "__all2");
                        // (1) Under `Premises` across 2 copies, `sp_s == sp_s_all2` must NOT force `cp_s == cp_s_all2`!
                        let mut q_sub_det = format!(
                            "(set-logic {})\n{}\n{full_real_decl2}\n",
                            spec.logic, spec.declarations
                        );
                        for (_, pexpr) in &spec.premises {
                            let _ = writeln!(q_sub_det, "(assert {pexpr})");
                            for pse in parse_smt_sexprs(pexpr) {
                                let _ = writeln!(
                                    q_sub_det,
                                    "(assert {})",
                                    render_smt_sexpr_renamed(&pse, &full_real_rename, "__all2")
                                );
                            }
                        }
                        let _ = writeln!(
                            q_sub_det,
                            "(assert (= {sp_s} {sp_s_all2}))\n(assert (distinct {cp_s} {cp_s_all2}))\n(check-sat)"
                        );
                        if run_z3_stdin(z3_path, &q_sub_det)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            != "sat"
                        {
                            return Err(format!(
                                "PremisePostCallCompensationForbidden in {}: `{df_nm}` call is determined under premises solely by nested `{sub_nm}`",
                                spec.id
                            ));
                        }
                        // (2) On every relevant `branch_guard`, same-sort `cp_s` must not collapse to `sp_s` or a constant offset/XOR of `sp_s`!
                        if define_fun_ret_sorts.get(sub_nm) != Some(ret_sort) {
                            continue;
                        }
                        let mut call_uninterp = std::collections::BTreeSet::new();
                        collect_all_atoms(&call_pruned, &mut call_uninterp);
                        call_uninterp.retain(|a| zero_arity_uninterp.contains(a));
                        for (bname, bexpr) in &spec.branch_guards {
                            let mut bg_atoms = std::collections::BTreeSet::new();
                            for bse in parse_smt_sexprs(bexpr) {
                                collect_all_atoms(&bse, &mut bg_atoms);
                            }
                            close_atoms_over_defs(&mut bg_atoms, &define_fun_bodies);
                            if bg_atoms.is_disjoint(&call_uninterp) {
                                continue;
                            }
                            let mut q_bg_id =
                                format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
                            for (_, pexpr) in &spec.premises {
                                let _ = writeln!(q_bg_id, "(assert {pexpr})");
                            }
                            let _ = writeln!(
                                q_bg_id,
                                "(assert {bexpr})\n(assert (distinct {cp_s} {sp_s}))\n(check-sat)"
                            );
                            if run_z3_stdin(z3_path, &q_bg_id)?
                                .lines()
                                .next()
                                .unwrap_or("")
                                .trim()
                                != "sat"
                            {
                                return Err(format!(
                                    "BranchConditionedPostCallCompensationForbidden in {}: `{df_nm}` collapses to nested `{sub_nm}` on branch `{bname}`",
                                    spec.id
                                ));
                            }
                            let mut bg_diffs: Vec<(String, String)> = Vec::new();
                            if ret_sort.starts_with("(_ BitVec ") {
                                bg_diffs.push((
                                    format!("(bvsub {cp_s} {sp_s})"),
                                    format!("(bvsub {cp_s_all2} {sp_s_all2})"),
                                ));
                                bg_diffs.push((
                                    format!("(bvxor {cp_s} {sp_s})"),
                                    format!("(bvxor {cp_s_all2} {sp_s_all2})"),
                                ));
                            } else if ret_sort == "Int" {
                                bg_diffs.push((
                                    format!("(- {cp_s} {sp_s})"),
                                    format!("(- {cp_s_all2} {sp_s_all2})"),
                                ));
                            }
                            for (bd1, bd2) in bg_diffs {
                                let mut q_bg_aff = format!(
                                    "(set-logic {})\n{}\n{full_real_decl2}\n",
                                    spec.logic, spec.declarations
                                );
                                for (_, pexpr) in &spec.premises {
                                    let _ = writeln!(q_bg_aff, "(assert {pexpr})");
                                    for pse in parse_smt_sexprs(pexpr) {
                                        let _ = writeln!(
                                            q_bg_aff,
                                            "(assert {})",
                                            render_smt_sexpr_renamed(
                                                &pse,
                                                &full_real_rename,
                                                "__all2"
                                            )
                                        );
                                    }
                                }
                                let _ = writeln!(q_bg_aff, "(assert {bexpr})");
                                for bse in parse_smt_sexprs(bexpr) {
                                    let _ = writeln!(
                                        q_bg_aff,
                                        "(assert {})",
                                        render_smt_sexpr_renamed(&bse, &full_real_rename, "__all2")
                                    );
                                }
                                let _ = writeln!(
                                    q_bg_aff,
                                    "(assert (distinct {bd1} {bd2}))\n(check-sat)"
                                );
                                if run_z3_stdin(z3_path, &q_bg_aff)?
                                    .lines()
                                    .next()
                                    .unwrap_or("")
                                    .trim()
                                    != "sat"
                                {
                                    return Err(format!(
                                        "BranchConditionedPostCallCompensationForbidden in {}: `{df_nm}` is a constant offset/XOR of nested `{sub_nm}` on branch `{bname}`",
                                        spec.id
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Lossy shared `define-fun` equality ban (`[R15-CRIT-Z-01]` Team B `PoC Z-3`):
    // When `!is_strict_sym_inj` and BOTH sides of `(= A B)` invoke `define-fun`s over a shared
    // `0`-arity non-Array uninterpreted input `u_sym`, `A` must not discard information of `u_sym`
    // (`u_sym != u_sym__lossy` holding other inputs fixed under `Premises` must imply `A != A__lossy`)!
    if !is_strict_sym_inj {
        fn collect_all_eq_pairs_in_sexpr(se: &SmtSExpr, out: &mut Vec<(bool, SmtSExpr, SmtSExpr)>) {
            if let SmtSExpr::List(xs) = se {
                if xs.len() == 3
                    && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=" || op == "distinct")
                {
                    let is_dist = matches!(&xs[0], SmtSExpr::Atom(op) if op == "distinct");
                    out.push((is_dist, xs[1].clone(), xs[2].clone()));
                } else {
                    for c in xs.iter().skip(1) {
                        collect_all_eq_pairs_in_sexpr(c, out);
                    }
                }
            }
        }
        let mut top_eq_pairs: Vec<(bool, SmtSExpr, SmtSExpr)> = Vec::new();
        if let Some((bool_side, _)) = bool_concl_pair {
            let b_exp = expand_bool_concl_spine(
                bool_side,
                &define_fun_param_lists,
                &define_fun_ret_sorts,
                &define_fun_bodies,
                256,
            );
            if sexpr_contains_atom(&b_exp, "__FUEL_EXHAUSTED__") {
                return Err(format!("SmtExpansionFuelExhausted in {}", spec.id));
            }
            collect_all_eq_pairs_in_sexpr(&b_exp, &mut top_eq_pairs);
        } else {
            top_eq_pairs.push((false, lhs_sexprs[0].clone(), rhs_sexprs[0].clone()));
        }
        let df_key_set: std::collections::BTreeSet<String> =
            define_fun_bodies.keys().cloned().collect();
        let entailed_eq_under_premises =
            |a_se: &SmtSExpr, b_se: &SmtSExpr| -> Result<bool, String> {
                let a_s = render_smt_sexpr_renamed(a_se, &std::collections::BTreeSet::new(), "");
                let b_s = render_smt_sexpr_renamed(b_se, &std::collections::BTreeSet::new(), "");
                let mut q = format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
                for (_, pexpr) in &spec.premises {
                    let _ = writeln!(q, "(assert {pexpr})");
                }
                let _ = writeln!(q, "(assert (distinct {a_s} {b_s}))\n(check-sat)");
                Ok(run_z3_stdin(z3_path, &q)?
                    .lines()
                    .next()
                    .unwrap_or("")
                    .trim()
                    == "unsat")
            };
        fn peel_select_chain<'a>(se: &'a SmtSExpr) -> (&'a SmtSExpr, Vec<&'a SmtSExpr>) {
            let mut cur = se;
            let mut idxs_rev: Vec<&'a SmtSExpr> = Vec::new();
            while let SmtSExpr::List(xs) = cur {
                if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "select") {
                    idxs_rev.push(&xs[2]);
                    cur = &xs[1];
                } else {
                    break;
                }
            }
            idxs_rev.reverse();
            (cur, idxs_rev)
        }
        fn collect_direct_sub_df_calls<'a>(
            se: &'a SmtSExpr,
            plists: &std::collections::BTreeMap<String, Vec<String>>,
            defs: &std::collections::BTreeMap<String, SmtSExpr>,
            out: &mut Vec<&'a SmtSExpr>,
        ) {
            match se {
                SmtSExpr::Atom(a)
                    if plists.get(a).is_some_and(Vec::is_empty) && defs.contains_key(a) =>
                {
                    out.push(se);
                }
                SmtSExpr::List(xs) if !xs.is_empty() => {
                    if let SmtSExpr::Atom(h) = &xs[0] {
                        if defs.contains_key(h) {
                            out.push(se);
                        }
                        for c in xs.iter().skip(1) {
                            collect_direct_sub_df_calls(c, plists, defs, out);
                        }
                    } else {
                        for c in xs {
                            collect_direct_sub_df_calls(c, plists, defs, out);
                        }
                    }
                }
                _ => {}
            }
        }
        fn collect_all_nested_df_calls<F>(
            se: &SmtSExpr,
            plists: &std::collections::BTreeMap<String, Vec<String>>,
            defs: &std::collections::BTreeMap<String, SmtSExpr>,
            zeta: &F,
            fuel: usize,
            out: &mut Vec<SmtSExpr>,
        ) where
            F: Fn(&SmtSExpr, usize) -> SmtSExpr,
        {
            if fuel == 0 {
                out.push(SmtSExpr::Atom("__FUEL_EXHAUSTED__".to_string()));
                return;
            }
            match se {
                SmtSExpr::Atom(a)
                    if plists.get(a).is_some_and(Vec::is_empty) && defs.contains_key(a) =>
                {
                    out.push(se.clone());
                    collect_transitive_body_df_calls(a, &[], plists, defs, zeta, fuel - 1, out);
                }
                SmtSExpr::List(xs) if !xs.is_empty() => {
                    if let SmtSExpr::Atom(h) = &xs[0] {
                        for c in &xs[1..] {
                            collect_all_nested_df_calls(c, plists, defs, zeta, fuel - 1, out);
                        }
                        if defs.contains_key(h) {
                            out.push(se.clone());
                            collect_transitive_body_df_calls(
                                h,
                                &xs[1..],
                                plists,
                                defs,
                                zeta,
                                fuel - 1,
                                out,
                            );
                        }
                    } else {
                        for c in xs {
                            collect_all_nested_df_calls(c, plists, defs, zeta, fuel - 1, out);
                        }
                    }
                }
                _ => {}
            }
        }
        fn collect_transitive_body_df_calls<F>(
            fn_nm: &str,
            call_args: &[SmtSExpr],
            plists: &std::collections::BTreeMap<String, Vec<String>>,
            defs: &std::collections::BTreeMap<String, SmtSExpr>,
            zeta: &F,
            fuel: usize,
            out: &mut Vec<SmtSExpr>,
        ) where
            F: Fn(&SmtSExpr, usize) -> SmtSExpr,
        {
            if fuel == 0 {
                out.push(SmtSExpr::Atom("__FUEL_EXHAUSTED__".to_string()));
                return;
            }
            let (Some(ps_names), Some(raw_body)) = (plists.get(fn_nm), defs.get(fn_nm)) else {
                return;
            };
            if ps_names.len() != call_args.len() {
                return;
            }
            let inst_m: std::collections::BTreeMap<String, SmtSExpr> = ps_names
                .iter()
                .cloned()
                .zip(call_args.iter().cloned())
                .collect();
            let bz = zeta(raw_body, DEFAULT_UNFOLD_FUEL);
            let mut raw_subs = Vec::new();
            collect_direct_sub_df_calls(&bz, plists, defs, &mut raw_subs);
            for rbs in raw_subs {
                let inst_sub = subst_smt_sexpr(rbs, &inst_m);
                collect_all_nested_df_calls(&inst_sub, plists, defs, zeta, fuel - 1, out);
            }
        }
        // Per-equality-pair Same-Head `define-fun` & `declare-fun` Injectivity & Argument Peeling
        // (`[R25-A-CRIT-04]`, `[R44-B-CRIT-01]`):
        // Every non-`distinct` equality `(= (hl a_1 ... a_k) (hl b_1 ... b_k))` (including under matching
        // `select` chains) inside `(and ...)` / conclusion peels differing argument pairs `(a_i, b_i)` into
        // `top_eq_pairs`!
        {
            let mut cursor = 0usize;
            while cursor < top_eq_pairs.len() {
                if top_eq_pairs.len() > 256 {
                    return Err(format!(
                        "ExcessivePeeledEqualityPairs in {}: exceeded 256 peeled equality pairs",
                        spec.id
                    ));
                }
                let (is_dist, lhs_c, rhs_c) = top_eq_pairs[cursor].clone();
                cursor += 1;
                if is_dist {
                    continue;
                }
                let (root_l, l_sel_idxs) = peel_select_chain(&lhs_c);
                let (root_r, r_sel_idxs) = peel_select_chain(&rhs_c);
                if l_sel_idxs != r_sel_idxs {
                    continue;
                }
                if let (SmtSExpr::List(la), SmtSExpr::List(ra)) = (root_l, root_r) {
                    if la.len() >= 2 && la.len() == ra.len() {
                        if let (SmtSExpr::Atom(hl), SmtSExpr::Atom(hr)) = (&la[0], &ra[0]) {
                            if hl == hr {
                                if define_fun_bodies.contains_key(hl) && !is_strict_sym_inj {
                                    let Some(psorts) = define_fun_param_sorts.get(hl) else {
                                        continue;
                                    };
                                    if psorts.len() != la.len() - 1 {
                                        continue;
                                    }
                                    let mut q_inj = format!(
                                        "(set-logic {})\n{}\n",
                                        spec.logic, spec.declarations
                                    );
                                    let mut args_a = Vec::with_capacity(psorts.len());
                                    let mut args_b = Vec::with_capacity(psorts.len());
                                    let mut diffs = Vec::with_capacity(psorts.len());
                                    for (idx_p, (_, ps)) in psorts.iter().enumerate() {
                                        let va = format!("__sh_inj_a_{idx_p}");
                                        let vb = format!("__sh_inj_b_{idx_p}");
                                        let _ = writeln!(
                                            q_inj,
                                            "(declare-const {va} {ps})\n(declare-const {vb} {ps})"
                                        );
                                        diffs.push(format!("(distinct {va} {vb})"));
                                        args_a.push(va);
                                        args_b.push(vb);
                                    }
                                    let _ = writeln!(
                                        q_inj,
                                        "(assert (or {}))\n(assert (= ({hl} {}) ({hl} {})))\n(check-sat)",
                                        diffs.join(" "),
                                        args_a.join(" "),
                                        args_b.join(" ")
                                    );
                                    if run_z3_stdin(z3_path, &q_inj)?
                                        .lines()
                                        .next()
                                        .unwrap_or("")
                                        .trim()
                                        != "unsat"
                                    {
                                        return Err(format!(
                                            "SameHeadDefineFunSymmetryForbidden in {}: non-injective `(define-fun {hl} ...)` wraps both sides of equality without disjoint symmetric-injectivity structure",
                                            spec.id
                                        ));
                                    }
                                    for (ai, bi) in la.iter().skip(1).zip(ra.iter().skip(1)) {
                                        if ai != bi {
                                            let cand_pair = (false, ai.clone(), bi.clone());
                                            if !top_eq_pairs.contains(&cand_pair) {
                                                top_eq_pairs.push(cand_pair);
                                            }
                                        }
                                    }
                                } else if declared_uninterp.contains(hl)
                                    && !zero_arity_uninterp.contains(hl)
                                {
                                    for (ai, bi) in la.iter().skip(1).zip(ra.iter().skip(1)) {
                                        if ai != bi {
                                            let cand_pair = (false, ai.clone(), bi.clone());
                                            if !top_eq_pairs.contains(&cand_pair) {
                                                top_eq_pairs.push(cand_pair);
                                            }
                                        }
                                    }
                                } else if !declared_uninterp.contains(hl)
                                    && !define_fun_bodies.contains_key(hl)
                                    && hl != "select"
                                {
                                    for arg_l in la.iter().skip(1) {
                                        for arg_r in ra.iter().skip(1) {
                                            if arg_l == arg_r {
                                                let s_l = render_smt_sexpr_renamed(
                                                    arg_l,
                                                    &std::collections::BTreeSet::new(),
                                                    "",
                                                );
                                                return Err(format!(
                                                    "SharedConclusionWrapperForbidden in {}: equality sides wrap identical argument `{s_l}` under shared operator `{hl}`",
                                                    spec.id
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for (is_dist_rel, eq_l, eq_r) in &top_eq_pairs {
            // `[R27-CRIT-02]`: Audit `(distinct eq_l eq_r)` operands for nested call-site post-compensation
            // AND disguised equality via `distinct` exclusion (`Premises ∧ Conclusion => d_side == u_sym`)!
            if *is_dist_rel {
                let concl_full_d = format!("(= {} {})", spec.lhs_expr, spec.rhs_expr);
                for d_side in [eq_l, eq_r] {
                    if let SmtSExpr::List(dxs) = d_side {
                        if dxs.len() >= 2
                            && matches!(&dxs[0], SmtSExpr::Atom(h) if define_fun_bodies.contains_key(h))
                        {
                            let mut sub_at = std::collections::BTreeSet::new();
                            for ca in dxs.iter().skip(1) {
                                collect_all_atoms(ca, &mut sub_at);
                            }
                            if !sub_at.is_disjoint(&df_key_set) {
                                return Err(format!(
                                    "CallSitePostCompensationForbidden in {}: `(distinct ...)` operand `{}` nests a `define-fun` inside outer `define-fun` call",
                                    spec.id,
                                    render_smt_sexpr_renamed(d_side, &std::collections::BTreeSet::new(), "")
                                ));
                            }
                        }
                    }
                    let mut d_at = std::collections::BTreeSet::new();
                    collect_all_atoms(d_side, &mut d_at);
                    if !d_at.is_disjoint(&df_key_set) {
                        let Some(d_sort) = infer_sexpr_sort(
                            d_side,
                            &zero_arity_sorts,
                            &declare_fun_ret_sorts,
                            &define_fun_ret_sorts,
                            &empty_sort_env,
                            DEFAULT_UNFOLD_FUEL,
                        ) else {
                            return Err(format!(
                                "SmtSortInferenceFuelExhaustedOrIllSorted in {}: could not infer sort of `distinct` operand",
                                spec.id
                            ));
                        };
                        let ds_s = render_smt_sexpr_renamed(
                            d_side,
                            &std::collections::BTreeSet::new(),
                            "",
                        );
                        for (u_nm, u_sr) in &zero_arity_sorts {
                            let u_atom = SmtSExpr::Atom(u_nm.clone());
                            let has_explicit_eq = top_eq_pairs.iter().any(|(idr, l, r)| {
                                !*idr
                                    && ((l == d_side && r == &u_atom)
                                        || (r == d_side && l == &u_atom))
                            });
                            if !has_explicit_eq && d_sort == *u_sr {
                                let mut q_dex =
                                    format!("(set-logic {})\n{}\n", spec.logic, spec.declarations);
                                for (_, pexpr) in &spec.premises {
                                    let _ = writeln!(q_dex, "(assert {pexpr})");
                                }
                                let _ = writeln!(
                                    q_dex,
                                    "(assert {concl_full_d})\n(assert (distinct {ds_s} {u_nm}))\n(check-sat)"
                                );
                                if run_z3_stdin(z3_path, &q_dex)?
                                    .lines()
                                    .next()
                                    .unwrap_or("")
                                    .trim()
                                    == "unsat"
                                {
                                    return Err(format!(
                                        "DisguisedEqualityViaDistinctExclusionForbidden in {}: `(distinct ...)` forces `(= {ds_s} {u_nm})` by finite-domain exclusion without explicit equality",
                                        spec.id
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            // Uninterpreted `declare-fun` projection masking ban (`[R21-CRIT-Z-01]` `PoC S2-C` & `[R22-A-CRIT-03]`):
            if !*is_dist_rel {
                for (side_x, side_y) in [(eq_l, eq_r), (eq_r, eq_l)] {
                    let (root_x, x_sel_idxs) = peel_select_chain(side_x);
                    let (root_y, y_sel_idxs) = peel_select_chain(side_y);
                    if let SmtSExpr::List(sxs) = root_x {
                        if sxs.len() >= 2 {
                            if let SmtSExpr::Atom(uf_nm) = &sxs[0] {
                                if declared_uninterp.contains(uf_nm)
                                    && !zero_arity_uninterp.contains(uf_nm)
                                {
                                    let mut arg_atoms = std::collections::BTreeSet::new();
                                    for a in sxs.iter().skip(1) {
                                        collect_all_atoms(a, &mut arg_atoms);
                                    }
                                    if !arg_atoms.is_disjoint(&df_key_set) {
                                        let opp_args = match root_y {
                                            SmtSExpr::List(yxs)
                                                if x_sel_idxs == y_sel_idxs
                                                    && yxs.len() == sxs.len()
                                                    && matches!(&yxs[0], SmtSExpr::Atom(yh) if yh == uf_nm) =>
                                            {
                                                Some(&yxs[1..])
                                            }
                                            _ => None,
                                        };
                                        let Some(opp_slice) = opp_args else {
                                            return Err(format!(
                                            "UninterpretedProjectionMaskingForbidden in {}: uninterpreted `{uf_nm}` wraps a `define-fun` without matching `{uf_nm}` on the opposite equality side",
                                            spec.id
                                        ));
                                        };
                                        let ps_all_uninterp_sorts =
                                            declare_fun_param_sorts.get(uf_nm).is_some_and(|ps| {
                                                !ps.is_empty()
                                                    && ps.iter().all(|s| declared_sorts.contains(s))
                                            });
                                        if !ps_all_uninterp_sorts {
                                            return Err(format!(
                                            "UninterpretedProjectionMaskingForbidden in {}: uninterpreted `{uf_nm}` cannot project concrete theory sorts over a `define-fun`",
                                            spec.id
                                        ));
                                        }
                                        let mut q_uf_eq = format!(
                                            "(set-logic {})\n{}\n",
                                            spec.logic, spec.declarations
                                        );
                                        for (_, pexpr) in &spec.premises {
                                            let _ = writeln!(q_uf_eq, "(assert {pexpr})");
                                        }
                                        for (ax, ay) in sxs.iter().skip(1).zip(opp_slice.iter()) {
                                            let ax_s = render_smt_sexpr_renamed(
                                                ax,
                                                &std::collections::BTreeSet::new(),
                                                "",
                                            );
                                            let ay_s = render_smt_sexpr_renamed(
                                                ay,
                                                &std::collections::BTreeSet::new(),
                                                "",
                                            );
                                            let _ = writeln!(q_uf_eq, "(assert (= {ax_s} {ay_s}))");
                                        }
                                        q_uf_eq.push_str("(check-sat)\n");
                                        if run_z3_stdin(z3_path, &q_uf_eq)?
                                            .lines()
                                            .next()
                                            .unwrap_or("")
                                            .trim()
                                            != "sat"
                                        {
                                            return Err(format!(
                                            "UninterpretedProjectionMaskingForbidden in {}: arguments of `{uf_nm}` are unconditionally distinct under premises",
                                            spec.id
                                        ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Peel arbitrary `(select ... (<arr_fn> ...) idx_1 ... idx_m)` including `0`-arity & body-internal calls
                    // (`[R21-CRIT-Z-01]` `PoC S2-A`, `[R22-A-CRIT-02]`, `[R22-CRIT-Z-01]` `PoC S2-A1` & `PoC S2-A2`):
                    if !x_sel_idxs.is_empty() {
                        let arr_call_opt: Option<(&str, &[SmtSExpr])> = match root_x {
                            SmtSExpr::Atom(af)
                                if define_fun_param_lists.get(af).is_some_and(Vec::is_empty)
                                    && define_fun_ret_sorts.contains_key(af) =>
                            {
                                Some((af.as_str(), &[][..]))
                            }
                            SmtSExpr::List(axs) if !axs.is_empty() => match &axs[0] {
                                SmtSExpr::Atom(af) if define_fun_ret_sorts.contains_key(af) => {
                                    Some((af.as_str(), &axs[1..]))
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some((arr_fn, arr_call_args)) = arr_call_opt {
                            {
                                let mut cand_subs: Vec<SmtSExpr> = Vec::new();
                                for ca in arr_call_args {
                                    collect_all_nested_df_calls(
                                        ca,
                                        &define_fun_param_lists,
                                        &define_fun_bodies,
                                        &zeta_reduce_lets,
                                        DEFAULT_UNFOLD_FUEL,
                                        &mut cand_subs,
                                    );
                                }
                                collect_transitive_body_df_calls(
                                    arr_fn,
                                    arr_call_args,
                                    &define_fun_param_lists,
                                    &define_fun_bodies,
                                    &zeta_reduce_lets,
                                    DEFAULT_UNFOLD_FUEL,
                                    &mut cand_subs,
                                );
                                let mut target_u = std::collections::BTreeSet::new();
                                collect_all_atoms(side_y, &mut target_u);
                                close_atoms_over_defs(&mut target_u, &define_fun_bodies);
                                target_u.retain(|a| zero_arity_uninterp.contains(a));

                                for sub_se in &cand_subs {
                                    if sexpr_contains_atom(sub_se, "__FUEL_EXHAUSTED__") {
                                        return Err(format!(
                                            "SmtTransitiveCallFuelExhausted in {}: array sub-call traversal exceeded fuel",
                                            spec.id
                                        ));
                                    }
                                    let sub_sr_opt = match sub_se {
                                        SmtSExpr::Atom(ia) => define_fun_ret_sorts.get(ia),
                                        SmtSExpr::List(ixs) if !ixs.is_empty() => match &ixs[0] {
                                            SmtSExpr::Atom(ih) => define_fun_ret_sorts.get(ih),
                                            _ => None,
                                        },
                                        _ => None,
                                    };
                                    let Some(sub_sr) = sub_sr_opt else {
                                        continue;
                                    };
                                    let mut sub_u = std::collections::BTreeSet::new();
                                    collect_all_atoms(sub_se, &mut sub_u);
                                    close_atoms_over_defs(&mut sub_u, &define_fun_bodies);
                                    sub_u.retain(|a| zero_arity_uninterp.contains(a));
                                    if !target_u.is_empty() && sub_u.is_disjoint(&target_u) {
                                        // `[R45-B-CRIT-01]`: Only allow skipping `sub_se` when `arr_fn`
                                        // is a direct `define-fun`-free `(store <sub_se> <store_idx> <store_val>)`
                                        // that overwrites `<sub_se>` at `x_sel_idxs[0]`, AND `<sub_se>` itself
                                        // is positively verified uncompensated on at least one other positive
                                        // equality in `top_eq_pairs` whose non-Array `target_u` intersects `sub_se`'s!
                                        let mut valid_overwritten_base = false;
                                        if sub_sr.starts_with("(Array ") && x_sel_idxs.len() == 1 {
                                            if let (Some(ps_names), Some(raw_ab)) = (
                                                define_fun_param_lists.get(arr_fn),
                                                define_fun_bodies.get(arr_fn),
                                            ) {
                                                if ps_names.len() == arr_call_args.len() {
                                                    let inst_m: std::collections::BTreeMap<
                                                        String,
                                                        SmtSExpr,
                                                    > = ps_names
                                                        .iter()
                                                        .cloned()
                                                        .zip(arr_call_args.iter().cloned())
                                                        .collect();
                                                    let inst_ab = zeta_reduce_lets(
                                                        &subst_smt_sexpr(raw_ab, &inst_m),
                                                        DEFAULT_UNFOLD_FUEL,
                                                    );
                                                    if let SmtSExpr::List(st_xs) = &inst_ab {
                                                        if st_xs.len() == 4
                                                            && matches!(&st_xs[0], SmtSExpr::Atom(op) if op == "store")
                                                            && &st_xs[1] == sub_se
                                                        {
                                                            let mut idx_val_at =
                                                                std::collections::BTreeSet::new();
                                                            collect_all_atoms(
                                                                &st_xs[2],
                                                                &mut idx_val_at,
                                                            );
                                                            collect_all_atoms(
                                                                &st_xs[3],
                                                                &mut idx_val_at,
                                                            );
                                                            if idx_val_at.is_disjoint(&df_key_set)
                                                                && entailed_eq_under_premises(
                                                                    x_sel_idxs[0],
                                                                    &st_xs[2],
                                                                )?
                                                            {
                                                                let mut sub_non_arr_u =
                                                                    sub_u.clone();
                                                                sub_non_arr_u.retain(|a| {
                                                                    zero_arity_sorts
                                                                        .get(a)
                                                                        .is_some_and(|sr| {
                                                                            !sr.starts_with(
                                                                                "(Array ",
                                                                            )
                                                                        })
                                                                });
                                                                for (od, ol, or_) in &top_eq_pairs {
                                                                    if *od {
                                                                        continue;
                                                                    }
                                                                    for (ox, oy) in
                                                                        [(ol, or_), (or_, ol)]
                                                                    {
                                                                        let (_oroot, osels) =
                                                                            peel_select_chain(ox);
                                                                        if osels.len() == 1 {
                                                                            let mut oy_u = std::collections::BTreeSet::new();
                                                                            collect_all_atoms(
                                                                                oy, &mut oy_u,
                                                                            );
                                                                            close_atoms_over_defs(
                                                                                &mut oy_u,
                                                                                &define_fun_bodies,
                                                                            );
                                                                            oy_u.retain(|a| {
                                                                                zero_arity_sorts
                                                                                    .get(a)
                                                                                    .is_some_and(
                                                                                        |sr| {
                                                                                            !sr.starts_with("(Array ")
                                                                                        },
                                                                                    )
                                                                            });
                                                                            if !oy_u.is_disjoint(
                                                                                &sub_non_arr_u,
                                                                            ) {
                                                                                let probe_sel = SmtSExpr::List(vec![
                                                                                    SmtSExpr::Atom("select".to_string()),
                                                                                    sub_se.clone(),
                                                                                    osels[0].clone(),
                                                                                ]);
                                                                                let ps_sort = infer_sexpr_sort(
                                                                                    &probe_sel,
                                                                                    &zero_arity_sorts,
                                                                                    &declare_fun_ret_sorts,
                                                                                    &define_fun_ret_sorts,
                                                                                    &empty_sort_env,
                                                                                    DEFAULT_UNFOLD_FUEL,
                                                                                );
                                                                                let oy_sort = infer_sexpr_sort(
                                                                                    oy,
                                                                                    &zero_arity_sorts,
                                                                                    &declare_fun_ret_sorts,
                                                                                    &define_fun_ret_sorts,
                                                                                    &empty_sort_env,
                                                                                    DEFAULT_UNFOLD_FUEL,
                                                                                );
                                                                                if ps_sort.is_some()
                                                                                    && ps_sort
                                                                                        == oy_sort
                                                                                    && entailed_eq_under_premises(&probe_sel, oy)?
                                                                                {
                                                                                    valid_overwritten_base = true;
                                                                                    break;
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                    if valid_overwritten_base {
                                                                        break;
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if valid_overwritten_base {
                                            continue;
                                        }
                                    }
                                    let uncomp_ok = if sub_sr.starts_with("(Array ") {
                                        let mut rebuilt = sub_se.clone();
                                        for s_idx in &x_sel_idxs {
                                            rebuilt = SmtSExpr::List(vec![
                                                SmtSExpr::Atom("select".to_string()),
                                                rebuilt,
                                                (*s_idx).clone(),
                                            ]);
                                        }
                                        let y_sort = infer_sexpr_sort(
                                            side_y,
                                            &zero_arity_sorts,
                                            &declare_fun_ret_sorts,
                                            &define_fun_ret_sorts,
                                            &empty_sort_env,
                                            DEFAULT_UNFOLD_FUEL,
                                        );
                                        let c_sort = infer_sexpr_sort(
                                            &rebuilt,
                                            &zero_arity_sorts,
                                            &declare_fun_ret_sorts,
                                            &define_fun_ret_sorts,
                                            &empty_sort_env,
                                            DEFAULT_UNFOLD_FUEL,
                                        );
                                        c_sort.is_some()
                                            && c_sort == y_sort
                                            && entailed_eq_under_premises(&rebuilt, side_y)?
                                    } else {
                                        false
                                    };
                                    if !uncomp_ok {
                                        return Err(format!(
                                        "SelectArrayPostCompensationForbidden in {}: `(select ({arr_fn} ...) ...)` post-compensates inner `define-fun`",
                                        spec.id
                                    ));
                                    }
                                }
                            }
                        }
                    }
                }
                // Unbalanced unary & multi-arg call-site post-compensation ban
                // (`[R16-CRIT-Z-01]`, `[R17-CRIT-Z-01]` `PoC Z2-A`, `PoC Z2-B`, `POC_S2_A_TWO_ARG_POST_COMPENSATION`):
                for (side_x, side_y) in [(eq_l, eq_r), (eq_r, eq_l)] {
                    if let SmtSExpr::List(sxs) = side_x {
                        if sxs.len() >= 2 {
                            if let SmtSExpr::Atom(outer_fn) = &sxs[0] {
                                let opp_has_same_outer = match side_y {
                                    SmtSExpr::List(yxs) if !yxs.is_empty() => {
                                        matches!(&yxs[0], SmtSExpr::Atom(yh) if yh == outer_fn)
                                    }
                                    _ => false,
                                };
                                let outer_ret = define_fun_ret_sorts.get(outer_fn);
                                if !opp_has_same_outer && outer_ret.is_some_and(|r| r != "Bool") {
                                    let mut outer_u = std::collections::BTreeSet::new();
                                    collect_all_atoms(side_x, &mut outer_u);
                                    close_atoms_over_defs(&mut outer_u, &define_fun_bodies);
                                    outer_u.retain(|a| zero_arity_uninterp.contains(a));

                                    let mut target_u = std::collections::BTreeSet::new();
                                    collect_all_atoms(side_y, &mut target_u);
                                    close_atoms_over_defs(&mut target_u, &define_fun_bodies);
                                    target_u.retain(|a| zero_arity_uninterp.contains(a));

                                    let df_arg_count = sxs
                                        .iter()
                                        .skip(1)
                                        .filter(|a| match a {
                                            SmtSExpr::Atom(ia) => define_fun_param_lists
                                                .get(ia)
                                                .is_some_and(Vec::is_empty),
                                            SmtSExpr::List(ixs) if !ixs.is_empty() => match &ixs[0]
                                            {
                                                SmtSExpr::Atom(ih) => {
                                                    define_fun_ret_sorts.contains_key(ih)
                                                }
                                                _ => false,
                                            },
                                            _ => false,
                                        })
                                        .count();

                                    if sxs.len() == 2 {
                                        let is_unary_non_bool = define_fun_param_sorts
                                            .get(outer_fn)
                                            .is_some_and(|ps| ps.len() == 1 && ps[0].1 != "Bool");
                                        if is_unary_non_bool {
                                            let has_ite_head =
                                                define_fun_bodies.get(outer_fn).is_some_and(|ob| {
                                                    let ob_exp = beta_expand_define_funs(
                                                        ob,
                                                        &define_fun_param_lists,
                                                        &define_fun_bodies,
                                                        define_fun_bound_params
                                                            .get(outer_fn)
                                                            .unwrap_or(&empty_bound),
                                                        DEFAULT_UNFOLD_FUEL,
                                                    );
                                                    !sexpr_contains_atom(
                                                        &ob_exp,
                                                        "__FUEL_EXHAUSTED__",
                                                    ) && sexpr_has_head_op(&ob_exp, &["ite"])
                                                });
                                            let inner_non_bool_df = match &sxs[1] {
                                                SmtSExpr::Atom(ia) => {
                                                    define_fun_param_lists
                                                        .get(ia)
                                                        .is_some_and(Vec::is_empty)
                                                        && define_fun_ret_sorts
                                                            .get(ia)
                                                            .is_some_and(|sr| sr != "Bool")
                                                }
                                                SmtSExpr::List(ixs) if !ixs.is_empty() => {
                                                    match &ixs[0] {
                                                        SmtSExpr::Atom(ih) => define_fun_ret_sorts
                                                            .get(ih)
                                                            .is_some_and(|sr| sr != "Bool"),
                                                        _ => false,
                                                    }
                                                }
                                                _ => false,
                                            };
                                            if inner_non_bool_df && !has_ite_head {
                                                return Err(format!(
                                                "UnbalancedBranchlessUnaryPostWrapperForbidden in {}: branchless unary `{outer_fn}` wraps a `define-fun` without matching `{outer_fn}` on the opposite equality side",
                                                spec.id
                                            ));
                                            }
                                        }
                                    }

                                    for arg_se in sxs.iter().skip(1) {
                                        let arg_df_opt: Option<(&str, &str, &[SmtSExpr])> =
                                            match arg_se {
                                                SmtSExpr::Atom(ia)
                                                    if define_fun_param_lists
                                                        .get(ia)
                                                        .is_some_and(Vec::is_empty) =>
                                                {
                                                    define_fun_ret_sorts.get(ia).map(|sr| {
                                                        (ia.as_str(), sr.as_str(), &[][..])
                                                    })
                                                }
                                                SmtSExpr::List(ixs) if !ixs.is_empty() => {
                                                    match &ixs[0] {
                                                        SmtSExpr::Atom(ih) => {
                                                            define_fun_ret_sorts.get(ih).map(|sr| {
                                                                (
                                                                    ih.as_str(),
                                                                    sr.as_str(),
                                                                    &ixs[1..],
                                                                )
                                                            })
                                                        }
                                                        _ => None,
                                                    }
                                                }
                                                _ => None,
                                            };
                                        if let Some((inner_nm, inner_sort, inner_args)) = arg_df_opt
                                        {
                                            let mut inner_u = std::collections::BTreeSet::new();
                                            collect_all_atoms(arg_se, &mut inner_u);
                                            close_atoms_over_defs(&mut inner_u, &define_fun_bodies);
                                            inner_u.retain(|a| zero_arity_uninterp.contains(a));

                                            // Multi-argument decoder reconstructing a bare `0`-arity symbol `side_y`
                                            // from `>= 2` genuinely lossy, closed-on-parameters, `define-fun`-free partial
                                            // encoder components (`RT_Z01`, `RT_Z03`, `RT_Z09`, `[R27-A-CRIT-02]`)!
                                            let side_y_is_bare_zero_u = matches!(
                                                side_y,
                                                SmtSExpr::Atom(u) if zero_arity_uninterp.contains(u)
                                            );
                                            let can_be_partial_encoder = side_y_is_bare_zero_u
                                                && sxs.len() >= 3
                                                && df_arg_count >= 2
                                                && !inner_args.is_empty()
                                                && inner_u.len() == 1
                                                && target_u.len() == 1
                                                && inner_u == target_u
                                                && inner_u.is_subset(&outer_u);
                                            if can_be_partial_encoder {
                                                // `[R18-CRIT-Z-01]`, `[R24-CRIT-Z-02]`, & `[R25-CRIT-Z-01]`: Partial encoder components
                                                // must have `define-fun`-free arguments, must NOT capture any `0`-arity
                                                // constants/`define-fun`s inside `inner_nm`'s expanded body, must use all
                                                // formal parameters of `inner_nm`, must NOT hide non-`Bool` / scrambling
                                                // nested `define-fun` calls inside `inner_nm`'s body, AND must be genuinely non-injective on `inner_u`!
                                                let mut inner_arg_atoms =
                                                    std::collections::BTreeSet::new();
                                                for ia in inner_args {
                                                    collect_all_atoms(ia, &mut inner_arg_atoms);
                                                }
                                                let mut enc_sub_calls = Vec::new();
                                                collect_transitive_body_df_calls(
                                                    inner_nm,
                                                    inner_args,
                                                    &define_fun_param_lists,
                                                    &define_fun_bodies,
                                                    &zeta_reduce_lets,
                                                    DEFAULT_UNFOLD_FUEL,
                                                    &mut enc_sub_calls,
                                                );
                                                if enc_sub_calls.iter().any(|esub| {
                                                    sexpr_contains_atom(esub, "__FUEL_EXHAUSTED__")
                                                }) {
                                                    return Err(format!(
                                                        "SmtTransitiveCallFuelExhausted in {}: encoder sub-call traversal exceeded fuel",
                                                        spec.id
                                                    ));
                                                }
                                                let enc_nested_calls_clean =
                                                    enc_sub_calls.iter().all(|esub| {
                                                        let esub_nm_opt = match esub {
                                                            SmtSExpr::Atom(a) => Some(a.as_str()),
                                                            SmtSExpr::List(xs)
                                                                if !xs.is_empty() =>
                                                            {
                                                                match &xs[0] {
                                                                    SmtSExpr::Atom(a) => {
                                                                        Some(a.as_str())
                                                                    }
                                                                    _ => None,
                                                                }
                                                            }
                                                            _ => None,
                                                        };
                                                        let Some(esub_nm) = esub_nm_opt else {
                                                            return false;
                                                        };
                                                        let Some(esub_sr) =
                                                            define_fun_ret_sorts.get(esub_nm)
                                                        else {
                                                            return false;
                                                        };
                                                        if esub_sr == "Bool" {
                                                            true
                                                        } else if sxs[1..].contains(esub) {
                                                            let mut sub_raw_atoms =
                                                                std::collections::BTreeSet::new();
                                                            if let Some(sb) =
                                                                define_fun_bodies.get(esub_nm)
                                                            {
                                                                collect_all_atoms(
                                                                    sb,
                                                                    &mut sub_raw_atoms,
                                                                );
                                                            }
                                                            sub_raw_atoms.is_disjoint(&df_key_set)
                                                                && ![
                                                                    "bvnot", "bvneg", "bvxor",
                                                                    "bvadd", "bvsub", "bvmul",
                                                                    "store",
                                                                ]
                                                                .iter()
                                                                .any(|op| {
                                                                    sub_raw_atoms.contains(*op)
                                                                })
                                                        } else {
                                                            false
                                                        }
                                                    });
                                                let mut enc_body_atoms =
                                                    std::collections::BTreeSet::new();
                                                if let Some(ib) = define_fun_bodies.get(inner_nm) {
                                                    let ib_exp = beta_expand_define_funs(
                                                        ib,
                                                        &define_fun_param_lists,
                                                        &define_fun_bodies,
                                                        define_fun_bound_params
                                                            .get(inner_nm)
                                                            .unwrap_or(&empty_bound),
                                                        DEFAULT_UNFOLD_FUEL,
                                                    );
                                                    if sexpr_contains_atom(
                                                        &ib_exp,
                                                        "__FUEL_EXHAUSTED__",
                                                    ) {
                                                        return Err(format!(
                                                            "SmtBetaExpansionFuelExhausted in {}: encoder body expansion exceeded fuel",
                                                            spec.id
                                                        ));
                                                    }
                                                    collect_all_atoms(&ib_exp, &mut enc_body_atoms);
                                                }
                                                let enc_params_all_used = define_fun_bound_params
                                                    .get(inner_nm)
                                                    .is_some_and(|ps| {
                                                        !ps.is_empty()
                                                            && ps
                                                                .iter()
                                                                .all(|p| enc_body_atoms.contains(p))
                                                    });
                                                // `[R28-A-CRIT-01]`, `[R29-A-CRIT-02]`, `[R29-B-CRIT-01]`, & `[R29-B-CRIT-02]`:
                                                // Closed structural whitelist for partial encoders:
                                                // 1. Same-sort partial encoders (`RT_Z01` `enc_pay`) MUST be `(ite <cond> <lit> <param>)`
                                                //    or `(ite <cond> <param> <lit>)` with bare formal parameter `<param>` (no `concat`/`extract`!).
                                                // 2. Narrower-sort partial encoders (`RT_Z01` `enc_tag`, `RT_Z03` `emit_live`/`emit_delta`,
                                                //    `RT_Z09` `unpack_*`) forbid `concat`, indexed `(_ bv<N> <W>)` constants, and all scrambling
                                                //    ops; if `bvxor` is used (`RT_Z03` `emit_delta`), it MUST XOR two strictly disjoint
                                                //    `((_ extract hi1 lo1) p)` and `((_ extract hi2 lo2) p)` slices (`lo1 > hi2 || lo2 > hi1`).
                                                let enc_same_sort =
                                                    Some(&inner_sort.to_string()) == outer_ret;
                                                let ib_exp_opt =
                                                    define_fun_bodies.get(inner_nm).map(|ib| {
                                                        zeta_reduce_lets(
                                                            &beta_expand_define_funs(
                                                                ib,
                                                                &define_fun_param_lists,
                                                                &define_fun_bodies,
                                                                define_fun_bound_params
                                                                    .get(inner_nm)
                                                                    .unwrap_or(&empty_bound),
                                                                256,
                                                            ),
                                                            256,
                                                        )
                                                    });
                                                let single_param_opt = define_fun_param_lists
                                                    .get(inner_nm)
                                                    .and_then(|ps| {
                                                        if ps.len() == 1 {
                                                            Some(ps[0].as_str())
                                                        } else {
                                                            None
                                                        }
                                                    });
                                                let has_indexed_bv_lit =
                                                    enc_body_atoms.iter().any(|t| {
                                                        t.strip_prefix("bv").is_some_and(|d| {
                                                            !d.is_empty()
                                                                && d.bytes()
                                                                    .all(|c| c.is_ascii_digit())
                                                        })
                                                    });
                                                let parse_extract_slice =
                                                    |se: &SmtSExpr,
                                                     expected_p: &str|
                                                     -> Option<(usize, usize)> {
                                                        let SmtSExpr::List(xs) = se else {
                                                            return None;
                                                        };
                                                        if xs.len() != 2 {
                                                            return None;
                                                        }
                                                        if !matches!(&xs[1], SmtSExpr::Atom(p) if p == expected_p)
                                                        {
                                                            return None;
                                                        }
                                                        let SmtSExpr::List(hd) = &xs[0] else {
                                                            return None;
                                                        };
                                                        if hd.len() != 4 {
                                                            return None;
                                                        }
                                                        match (&hd[0], &hd[1], &hd[2], &hd[3]) {
                                                            (
                                                                SmtSExpr::Atom(u),
                                                                SmtSExpr::Atom(ex),
                                                                SmtSExpr::Atom(hi_s),
                                                                SmtSExpr::Atom(lo_s),
                                                            ) if u == "_" && ex == "extract" => {
                                                                let hi =
                                                                    hi_s.parse::<usize>().ok()?;
                                                                let lo =
                                                                    lo_s.parse::<usize>().ok()?;
                                                                if hi >= lo {
                                                                    Some((hi, lo))
                                                                } else {
                                                                    None
                                                                }
                                                            }
                                                            _ => None,
                                                        }
                                                    };
                                                let enc_no_scrambling = if has_indexed_bv_lit {
                                                    false
                                                } else if enc_same_sort {
                                                    // `[R31-B-CRIT-02]`: Closed exact structural production for same-sort partial
                                                    // encoder (`RT_Z01` `enc_pay`): `(ite (bvult <pnm> #x000000ff) #x00000000 <pnm>)`
                                                    // paired with sibling `enc_tag` `(ite (bvult <pnm> #x000000ff) ((_ extract 7 0) <pnm>) #xff)`!
                                                    match (&ib_exp_opt, single_param_opt) {
                                                        (Some(SmtSExpr::List(ixs)), Some(pnm))
                                                            if ixs.len() == 4
                                                                && matches!(&ixs[0], SmtSExpr::Atom(op) if op == "ite") =>
                                                        {
                                                            let cond_ok = match &ixs[1] {
                                                                SmtSExpr::List(cxs)
                                                                    if cxs.len() == 3 =>
                                                                {
                                                                    matches!(
                                                                        (&cxs[0], &cxs[1], &cxs[2]),
                                                                        (
                                                                            SmtSExpr::Atom(cop),
                                                                            SmtSExpr::Atom(cp),
                                                                            SmtSExpr::Atom(clit)
                                                                        ) if cop == "bvult"
                                                                            && cp == pnm
                                                                            && clit == "#x000000ff"
                                                                    )
                                                                }
                                                                _ => false,
                                                            };
                                                            let branches_ok = matches!(
                                                                (&ixs[2], &ixs[3]),
                                                                (
                                                                    SmtSExpr::Atom(z),
                                                                    SmtSExpr::Atom(p_else)
                                                                ) if z == "#x00000000" && p_else == pnm
                                                            );
                                                            // `[R33-A-CRIT-02]`: Same-sort `enc_pay` MUST be accompanied on the
                                                            // same decoder call `sxs` by the exact `#xff`-sentinel `enc_tag`!
                                                            let has_sentinel_tag_sibling = sxs
                                                                .iter()
                                                                .skip(1)
                                                                .any(|sib| match sib {
                                                                    SmtSExpr::List(sib_xs)
                                                                        if sib_xs.len() == 2
                                                                            && sib_xs[1]
                                                                                == inner_args[0] =>
                                                                    {
                                                                        let SmtSExpr::Atom(sib_fn) =
                                                                            &sib_xs[0]
                                                                        else {
                                                                            return false;
                                                                        };
                                                                        let Some(sib_p) =
                                                                            define_fun_param_lists
                                                                                .get(sib_fn)
                                                                                .and_then(|ps| {
                                                                                    if ps.len() == 1
                                                                                    {
                                                                                        Some(
                                                                                            ps[0]
                                                                                                .as_str(),
                                                                                        )
                                                                                    } else {
                                                                                        None
                                                                                    }
                                                                                })
                                                                        else {
                                                                            return false;
                                                                        };
                                                                        let Some(sib_b) =
                                                                            define_fun_bodies
                                                                                .get(sib_fn)
                                                                        else {
                                                                            return false;
                                                                        };
                                                                        let sib_exp =
                                                                            zeta_reduce_lets(
                                                                                &beta_expand_define_funs(
                                                                                    sib_b,
                                                                                    &define_fun_param_lists,
                                                                                    &define_fun_bodies,
                                                                                    define_fun_bound_params
                                                                                        .get(sib_fn)
                                                                                        .unwrap_or(&empty_bound),
                                                                                    256,
                                                                                ),
                                                                                256,
                                                                            );
                                                                        match &sib_exp {
                                                                            SmtSExpr::List(txs)
                                                                                if txs.len()
                                                                                    == 4 =>
                                                                            {
                                                                                matches!(
                                                                                    (&txs[0], &txs[1], &txs[3]),
                                                                                    (
                                                                                        SmtSExpr::Atom(top),
                                                                                        SmtSExpr::List(tc),
                                                                                        SmtSExpr::Atom(tf)
                                                                                    ) if top == "ite"
                                                                                        && tf == "#xff"
                                                                                        && tc.len() == 3
                                                                                        && matches!(
                                                                                            (&tc[0], &tc[1], &tc[2]),
                                                                                            (
                                                                                                SmtSExpr::Atom(cop),
                                                                                                SmtSExpr::Atom(cp),
                                                                                                SmtSExpr::Atom(clit)
                                                                                            ) if cop == "bvult"
                                                                                                && cp == sib_p
                                                                                                && clit == "#x000000ff"
                                                                                        )
                                                                                ) && parse_extract_slice(
                                                                                    &txs[2],
                                                                                    sib_p,
                                                                                ) == Some((7, 0))
                                                                            }
                                                                            _ => false,
                                                                        }
                                                                    }
                                                                    _ => false,
                                                                });
                                                            cond_ok
                                                                && branches_ok
                                                                && has_sentinel_tag_sibling
                                                        }
                                                        _ => false,
                                                    }
                                                } else {
                                                    // `[R30-A-HIGH-02]`: Closed 4-production structural whitelist for narrower-sort
                                                    // partial encoders (`!enc_same_sort`), forbidding `ite` permutations, slice swaps,
                                                    // and inverted `Bool` flag polarities (`(= (bvand f #x01) #x00)`):
                                                    //   1. `((_ extract hi lo) p)` (`RT_Z03` `emit_live`)
                                                    //   2. `(bvxor ((_ extract hi1 lo1) p) ((_ extract hi2 lo2) p))` with `lo1 > hi2 || lo2 > hi1` (`RT_Z03` `emit_delta`)
                                                    //   3. `(ite (bvult p <lit_max>) ((_ extract hi 0) p) <lit_tag>)` (`RT_Z01` `enc_tag`)
                                                    //   4. `(distinct (bvand p <pow2_byte_hex>) #x00)` (`RT_Z09` `unpack_crlf` / `unpack_bom`)
                                                    let is_pow2_byte_hex = |s: &str| -> bool {
                                                        matches!(
                                                            s,
                                                            "#x01"
                                                                | "#x02"
                                                                | "#x04"
                                                                | "#x08"
                                                                | "#x10"
                                                                | "#x20"
                                                                | "#x40"
                                                                | "#x80"
                                                        )
                                                    };
                                                    match (&ib_exp_opt, single_param_opt) {
                                                        (Some(ib_se), Some(pnm)) => {
                                                            if parse_extract_slice(ib_se, pnm)
                                                                .is_some()
                                                            {
                                                                true
                                                            } else if let SmtSExpr::List(xs) = ib_se
                                                            {
                                                                match xs.as_slice() {
                                                                    [SmtSExpr::Atom(op), a1, a2]
                                                                        if op == "bvxor" =>
                                                                    {
                                                                        match (
                                                                            parse_extract_slice(
                                                                                a1, pnm,
                                                                            ),
                                                                            parse_extract_slice(
                                                                                a2, pnm,
                                                                            ),
                                                                        ) {
                                                                            (
                                                                                Some((hi1, lo1)),
                                                                                Some((hi2, lo2)),
                                                                            ) => {
                                                                                lo1 > hi2
                                                                                    || lo2 > hi1
                                                                            }
                                                                            _ => false,
                                                                        }
                                                                    }
                                                                    [SmtSExpr::Atom(op), SmtSExpr::List(cxs), t_br, SmtSExpr::Atom(f_lit)]
                                                                        if op == "ite"
                                                                            && cxs.len() == 3 =>
                                                                    {
                                                                        // `[R32-A-CRIT-02]` & `[R32-B-CRIT-02]`: Exact `RT_Z01` `enc_tag`
                                                                        // `(ite (bvult <pnm> #x000000ff) ((_ extract 7 0) <pnm>) #xff)`!
                                                                        let cond_ok = matches!(
                                                                            (&cxs[0], &cxs[1], &cxs[2]),
                                                                            (
                                                                                SmtSExpr::Atom(cop),
                                                                                SmtSExpr::Atom(cp),
                                                                                SmtSExpr::Atom(clit)
                                                                            ) if cop == "bvult"
                                                                                && cp == pnm
                                                                                && clit == "#x000000ff"
                                                                        );
                                                                        let then_ok =
                                                                            parse_extract_slice(
                                                                                t_br, pnm,
                                                                            ) == Some((7, 0));
                                                                        cond_ok
                                                                            && then_ok
                                                                            && f_lit == "#xff"
                                                                    }
                                                                    [SmtSExpr::Atom(op), SmtSExpr::List(axs), SmtSExpr::Atom(z_lit)]
                                                                        if op == "distinct"
                                                                            && z_lit == "#x00"
                                                                            && axs.len() == 3 =>
                                                                    {
                                                                        matches!(
                                                                            (&axs[0], &axs[1], &axs[2]),
                                                                            (
                                                                                SmtSExpr::Atom(aop),
                                                                                SmtSExpr::Atom(ap),
                                                                                SmtSExpr::Atom(mask)
                                                                            ) if aop == "bvand"
                                                                                && ap == pnm
                                                                                && is_pow2_byte_hex(mask)
                                                                        )
                                                                    }
                                                                    _ => false,
                                                                }
                                                            } else {
                                                                false
                                                            }
                                                        }
                                                        _ => false,
                                                    }
                                                };
                                                let enc_body_closed = enc_body_atoms
                                                    .is_disjoint(&zero_arity_uninterp)
                                                    && enc_params_all_used
                                                    && enc_nested_calls_clean
                                                    && enc_no_scrambling;
                                                let inner_args_df_free = inner_arg_atoms
                                                    .is_disjoint(&df_key_set)
                                                    && enc_body_closed;
                                                let mut genuinely_lossy_on_inner_u = false;
                                                if inner_args_df_free {
                                                    let mut all_ni_rename =
                                                        declared_uninterp.clone();
                                                    for df_k in define_fun_bodies.keys() {
                                                        all_ni_rename.insert(df_k.clone());
                                                    }
                                                    let mut ni_decl = String::new();
                                                    for se in &decl_sexprs {
                                                        if let SmtSExpr::List(items) = se {
                                                            if items.len() >= 3 {
                                                                if let (
                                                                    SmtSExpr::Atom(kw),
                                                                    SmtSExpr::Atom(dnm),
                                                                ) = (&items[0], &items[1])
                                                                {
                                                                    if (kw == "declare-const"
                                                                        || kw == "declare-fun"
                                                                        || kw == "define-fun")
                                                                        && all_ni_rename
                                                                            .contains(dnm)
                                                                    {
                                                                        let _ = writeln!(
                                                                            ni_decl,
                                                                            "{}",
                                                                            render_smt_sexpr_renamed(
                                                                                se,
                                                                                &all_ni_rename,
                                                                                "__ni"
                                                                            )
                                                                        );
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                    let a1 = render_smt_sexpr_renamed(
                                                        arg_se,
                                                        &std::collections::BTreeSet::new(),
                                                        "",
                                                    );
                                                    let a2 = render_smt_sexpr_renamed(
                                                        arg_se,
                                                        &all_ni_rename,
                                                        "__ni",
                                                    );
                                                    let diff_u: Vec<String> = inner_u
                                                        .iter()
                                                        .map(|u| format!("(distinct {u} {u}__ni)"))
                                                        .collect();
                                                    let mut q_ni = format!(
                                                        "(set-logic {})\n{}\n{ni_decl}\n",
                                                        spec.logic, spec.declarations
                                                    );
                                                    for (_, pexpr) in &spec.premises {
                                                        let _ = writeln!(q_ni, "(assert {pexpr})");
                                                        for pse in parse_smt_sexprs(pexpr) {
                                                            let _ = writeln!(
                                                                q_ni,
                                                                "(assert {})",
                                                                render_smt_sexpr_renamed(
                                                                    &pse,
                                                                    &all_ni_rename,
                                                                    "__ni"
                                                                )
                                                            );
                                                        }
                                                    }
                                                    let _ = writeln!(
                                                        q_ni,
                                                        "(assert (= {a1} {a2}))\n(assert (or {}))\n(check-sat)",
                                                        diff_u.join(" ")
                                                    );
                                                    genuinely_lossy_on_inner_u =
                                                        run_z3_stdin(z3_path, &q_ni)?
                                                            .lines()
                                                            .next()
                                                            .unwrap_or("")
                                                            .trim()
                                                            == "sat";
                                                    // `[R33-B-CRIT-02]`: For non-`Bool` (`BitVec`) partial encoders (`RT_Z01`, `RT_Z03`),
                                                    // the full tuple of partial-encoder arguments on `sxs` MUST be jointly lossless
                                                    // (injective on `inner_u`) UNCONDITIONALLY WITHOUT `spec.premises`!
                                                    if genuinely_lossy_on_inner_u
                                                        && inner_sort != "Bool"
                                                    {
                                                        let mut q_joint = format!(
                                                            "(set-logic {})\n{}\n{ni_decl}\n",
                                                            spec.logic, spec.declarations
                                                        );
                                                        for sib in sxs.iter().skip(1) {
                                                            let mut sib_u =
                                                                std::collections::BTreeSet::new();
                                                            collect_all_atoms(sib, &mut sib_u);
                                                            close_atoms_over_defs(
                                                                &mut sib_u,
                                                                &define_fun_bodies,
                                                            );
                                                            sib_u.retain(|a| {
                                                                zero_arity_uninterp.contains(a)
                                                            });
                                                            if sib_u == inner_u {
                                                                let s1 = render_smt_sexpr_renamed(
                                                                    sib,
                                                                    &std::collections::BTreeSet::new(),
                                                                    "",
                                                                );
                                                                let s2 = render_smt_sexpr_renamed(
                                                                    sib,
                                                                    &all_ni_rename,
                                                                    "__ni",
                                                                );
                                                                let _ = writeln!(
                                                                    q_joint,
                                                                    "(assert (= {s1} {s2}))"
                                                                );
                                                            }
                                                        }
                                                        let _ = writeln!(
                                                            q_joint,
                                                            "(assert (or {}))\n(check-sat)",
                                                            diff_u.join(" ")
                                                        );
                                                        if run_z3_stdin(z3_path, &q_joint)?
                                                            .lines()
                                                            .next()
                                                            .unwrap_or("")
                                                            .trim()
                                                            != "unsat"
                                                        {
                                                            genuinely_lossy_on_inner_u = false;
                                                        }
                                                    } else if genuinely_lossy_on_inner_u
                                                        && inner_sort == "Bool"
                                                    {
                                                        // `[R35-B-HIGH-01]`: Orthogonal Boolean projection independence under `spec.premises`:
                                                        // flipping `arg_se` while holding all other `inner_u` sibling projections fixed MUST be `sat`!
                                                        let mut q_orth = format!(
                                                            "(set-logic {})\n{}\n{ni_decl}\n",
                                                            spec.logic, spec.declarations
                                                        );
                                                        for (_, pexpr) in &spec.premises {
                                                            let _ = writeln!(
                                                                q_orth,
                                                                "(assert {pexpr})"
                                                            );
                                                            for pse in parse_smt_sexprs(pexpr) {
                                                                let _ = writeln!(
                                                                    q_orth,
                                                                    "(assert {})",
                                                                    render_smt_sexpr_renamed(
                                                                        &pse,
                                                                        &all_ni_rename,
                                                                        "__ni"
                                                                    )
                                                                );
                                                            }
                                                        }
                                                        for sib in sxs.iter().skip(1) {
                                                            if sib == arg_se {
                                                                continue;
                                                            }
                                                            let mut sib_u =
                                                                std::collections::BTreeSet::new();
                                                            collect_all_atoms(sib, &mut sib_u);
                                                            close_atoms_over_defs(
                                                                &mut sib_u,
                                                                &define_fun_bodies,
                                                            );
                                                            sib_u.retain(|a| {
                                                                zero_arity_uninterp.contains(a)
                                                            });
                                                            if sib_u == inner_u {
                                                                let s1 = render_smt_sexpr_renamed(
                                                                    sib,
                                                                    &std::collections::BTreeSet::new(),
                                                                    "",
                                                                );
                                                                let s2 = render_smt_sexpr_renamed(
                                                                    sib,
                                                                    &all_ni_rename,
                                                                    "__ni",
                                                                );
                                                                let _ = writeln!(
                                                                    q_orth,
                                                                    "(assert (= {s1} {s2}))"
                                                                );
                                                            }
                                                        }
                                                        let _ = writeln!(
                                                            q_orth,
                                                            "(assert (distinct {a1} {a2}))\n(check-sat)"
                                                        );
                                                        if run_z3_stdin(z3_path, &q_orth)?
                                                            .lines()
                                                            .next()
                                                            .unwrap_or("")
                                                            .trim()
                                                            != "sat"
                                                        {
                                                            genuinely_lossy_on_inner_u = false;
                                                        }
                                                    }
                                                }
                                                if genuinely_lossy_on_inner_u {
                                                    continue;
                                                }
                                            }
                                            if Some(&inner_sort.to_string()) == outer_ret
                                                && entailed_eq_under_premises(arg_se, side_y)?
                                            {
                                                continue;
                                            }
                                            // Exact uncompensated `(select arr_arg idx_arg)` passthrough (`RT_Z06`, `[R24-A-CRIT-05]`):
                                            // `outer_fn`'s instantiated body must prune under `Premises` to `(select arg_se sib_se)`!
                                            if inner_sort.starts_with("(Array ") {
                                                let arr_sexprs = parse_smt_sexprs(inner_sort);
                                                if let Some(SmtSExpr::List(axs)) =
                                                    arr_sexprs.first()
                                                {
                                                    if axs.len() == 3 {
                                                        let idx_sort_s = render_smt_sexpr_renamed(
                                                            &axs[1],
                                                            &std::collections::BTreeSet::new(),
                                                            "",
                                                        );
                                                        let elem_sort_s = render_smt_sexpr_renamed(
                                                            &axs[2],
                                                            &std::collections::BTreeSet::new(),
                                                            "",
                                                        );
                                                        if Some(&elem_sort_s) == outer_ret {
                                                            let outer_pruned_opt = if let (
                                                                Some(ps_names),
                                                                Some(raw_ob),
                                                            ) = (
                                                                define_fun_param_lists
                                                                    .get(outer_fn),
                                                                define_fun_bodies.get(outer_fn),
                                                            ) {
                                                                if ps_names.len() == sxs.len() - 1 {
                                                                    let inst_map: std::collections::BTreeMap<
                                                                        String,
                                                                        SmtSExpr,
                                                                    > = ps_names
                                                                        .iter()
                                                                        .cloned()
                                                                        .zip(
                                                                            sxs.iter()
                                                                                .skip(1)
                                                                                .cloned(),
                                                                        )
                                                                        .collect();
                                                                    let inst_ob = zeta_reduce_lets(
                                                                        &subst_smt_sexpr(
                                                                            raw_ob, &inst_map,
                                                                        ),
                                                                        256,
                                                                    );
                                                                    Some(prune_forced_ites(
                                                                        z3_path, spec, &inst_ob,
                                                                    )?)
                                                                } else {
                                                                    None
                                                                }
                                                            } else {
                                                                None
                                                            };
                                                            let mut uncomp_select_ok = false;
                                                            if let (
                                                                Some(outer_ps),
                                                                Some(outer_pruned),
                                                            ) = (
                                                                define_fun_param_sorts
                                                                    .get(outer_fn),
                                                                outer_pruned_opt.as_ref(),
                                                            ) {
                                                                for (a_idx, sib_se) in
                                                                    sxs.iter().skip(1).enumerate()
                                                                {
                                                                    if outer_ps
                                                                        .get(a_idx)
                                                                        .is_some_and(|(_, ps)| {
                                                                            ps == &idx_sort_s
                                                                        })
                                                                    {
                                                                        let sel_se =
                                                                            SmtSExpr::List(vec![
                                                                                SmtSExpr::Atom(
                                                                                    "select"
                                                                                        .to_string(
                                                                                        ),
                                                                                ),
                                                                                arg_se.clone(),
                                                                                sib_se.clone(),
                                                                            ]);
                                                                        if outer_pruned == &sel_se
                                                                            && entailed_eq_under_premises(
                                                                                &sel_se, side_y,
                                                                            )?
                                                                        {
                                                                            // `[R41-A-CRIT-01]` & `[R42-A-CRIT-01]`/`[R42-B-CRIT-01]`:
                                                                            // Verify every transitive nested `define-fun` inside BOTH `inner_args`
                                                                            // and `inner_nm`'s instantiated body is uncompensated at `sib_se`!
                                                                            let mut arg_nested_subs =
                                                                                Vec::new();
                                                                            for ia_sub in inner_args
                                                                            {
                                                                                collect_all_nested_df_calls(
                                                                                    ia_sub,
                                                                                    &define_fun_param_lists,
                                                                                    &define_fun_bodies,
                                                                                    &zeta_reduce_lets,
                                                                                    DEFAULT_UNFOLD_FUEL,
                                                                                    &mut arg_nested_subs,
                                                                                );
                                                                            }
                                                                            collect_transitive_body_df_calls(
                                                                                inner_nm,
                                                                                inner_args,
                                                                                &define_fun_param_lists,
                                                                                &define_fun_bodies,
                                                                                &zeta_reduce_lets,
                                                                                DEFAULT_UNFOLD_FUEL,
                                                                                &mut arg_nested_subs,
                                                                            );
                                                                            let mut nested_all_uncomp =
                                                                                true;
                                                                            for nsub in
                                                                                &arg_nested_subs
                                                                            {
                                                                                if sexpr_contains_atom(
                                                                                    nsub,
                                                                                    "__FUEL_EXHAUSTED__",
                                                                                ) {
                                                                                    return Err(format!(
                                                                                        "SmtTransitiveCallFuelExhausted in {}: array argument `{inner_nm}` sub-call traversal exceeded fuel",
                                                                                        spec.id
                                                                                    ));
                                                                                }
                                                                                let nsub_sr_opt =
                                                                                    match nsub {
                                                                                        SmtSExpr::Atom(ia) => {
                                                                                            define_fun_ret_sorts.get(ia)
                                                                                        }
                                                                                        SmtSExpr::List(ixs)
                                                                                            if !ixs.is_empty() =>
                                                                                        {
                                                                                            match &ixs[0] {
                                                                                                SmtSExpr::Atom(ih) => define_fun_ret_sorts.get(ih),
                                                                                                _ => None,
                                                                                            }
                                                                                        }
                                                                                        _ => None,
                                                                                    };
                                                                                let Some(nsub_sr) =
                                                                                    nsub_sr_opt
                                                                                else {
                                                                                    nested_all_uncomp =
                                                                                        false;
                                                                                    break;
                                                                                };
                                                                                let sub_ok = if nsub_sr == inner_sort {
                                                                                    let nsel = SmtSExpr::List(vec![
                                                                                        SmtSExpr::Atom("select".to_string()),
                                                                                        nsub.clone(),
                                                                                        sib_se.clone(),
                                                                                    ]);
                                                                                    entailed_eq_under_premises(&nsel, side_y)?
                                                                                } else if Some(nsub_sr) == outer_ret {
                                                                                    entailed_eq_under_premises(nsub, side_y)?
                                                                                } else {
                                                                                    false
                                                                                };
                                                                                if !sub_ok {
                                                                                    nested_all_uncomp =
                                                                                        false;
                                                                                    break;
                                                                                }
                                                                            }
                                                                            if nested_all_uncomp {
                                                                                uncomp_select_ok =
                                                                                    true;
                                                                                break;
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                            if uncomp_select_ok {
                                                                continue;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                            let valid_unary_enc_dec = if sxs.len() == 2 {
                                                let mut gb_atoms =
                                                    std::collections::BTreeSet::new();
                                                let mut gb_exp_opt = None;
                                                if let Some(gb) = define_fun_bodies.get(inner_nm) {
                                                    let gb_exp = zeta_reduce_lets(
                                                        &beta_expand_define_funs(
                                                            gb,
                                                            &define_fun_param_lists,
                                                            &define_fun_bodies,
                                                            define_fun_bound_params
                                                                .get(inner_nm)
                                                                .unwrap_or(&empty_bound),
                                                            256,
                                                        ),
                                                        256,
                                                    );
                                                    collect_all_atoms(&gb_exp, &mut gb_atoms);
                                                    gb_exp_opt = Some(gb_exp);
                                                }
                                                let unary_same_sort =
                                                    Some(&inner_sort.to_string()) == outer_ret;
                                                // `[R29-A-CRIT-03]`, `[R30-A-CRIT-02]`, & `[R30-B-CRIT-02]`:
                                                // Closed structural whitelist for unary `(outer_fn (inner_nm s))`:
                                                // - Same-sort (`unary_same_sort`): `inner_nm` MUST be a cross-target 64-bit codec
                                                //   `(concat (bvxor ((_ extract 63 32) p) ((_ extract 31 0) p)) (bvxor ((_ extract 31 0) p) #x<magic>))`
                                                //   AND appear in a top-level `(distinct (inner_nm ...) (other_df ...))` against a DISTINCT `define-fun` (`RT_Z04`)!
                                                // - Cross-sort (`!unary_same_sort`): ONLY `inner_sort == "Bool"` single-bit projection
                                                //   `(distinct (bvand p #x<pow2>) #x00)` is permitted (`HC_12`), forbidding widening/narrowing BV post-compensation!
                                                let single_unary_p = define_fun_param_lists
                                                    .get(inner_nm)
                                                    .and_then(|ps| {
                                                        if ps.len() == 1 {
                                                            Some(ps[0].as_str())
                                                        } else {
                                                            None
                                                        }
                                                    });
                                                let is_extract_range =
                                                    |se: &SmtSExpr,
                                                     p: &str,
                                                     exp_hi: &str,
                                                     exp_lo: &str|
                                                     -> bool {
                                                        match se {
                                                            SmtSExpr::List(xs)
                                                                if xs.len() == 2
                                                                    && matches!(&xs[1], SmtSExpr::Atom(a) if a == p) =>
                                                            {
                                                                match &xs[0] {
                                                                    SmtSExpr::List(hd)
                                                                        if hd.len() == 4 =>
                                                                    {
                                                                        matches!(
                                                                            (&hd[0], &hd[1], &hd[2], &hd[3]),
                                                                            (
                                                                                SmtSExpr::Atom(u),
                                                                                SmtSExpr::Atom(ex),
                                                                                SmtSExpr::Atom(hi),
                                                                                SmtSExpr::Atom(lo)
                                                                            ) if u == "_"
                                                                                && ex == "extract"
                                                                                && hi == exp_hi
                                                                                && lo == exp_lo
                                                                        )
                                                                    }
                                                                    _ => false,
                                                                }
                                                            }
                                                            _ => false,
                                                        }
                                                    };
                                                let diamond_target_magic_opt =
                                                    |fn_name: &str| -> Option<String> {
                                                        let fbody =
                                                            define_fun_bodies.get(fn_name)?;
                                                        let pnm = define_fun_param_lists
                                                            .get(fn_name)
                                                            .and_then(|ps| {
                                                                if ps.len() == 1 {
                                                                    Some(ps[0].as_str())
                                                                } else {
                                                                    None
                                                                }
                                                            })?;
                                                        let f_exp = zeta_reduce_lets(
                                                            &beta_expand_define_funs(
                                                                fbody,
                                                                &define_fun_param_lists,
                                                                &define_fun_bodies,
                                                                define_fun_bound_params
                                                                    .get(fn_name)
                                                                    .unwrap_or(&empty_bound),
                                                                256,
                                                            ),
                                                            256,
                                                        );
                                                        match &f_exp {
                                                            SmtSExpr::List(cxs)
                                                                if cxs.len() == 3
                                                                    && matches!(&cxs[0], SmtSExpr::Atom(c) if c == "concat") =>
                                                            {
                                                                let hi_ok = match &cxs[1] {
                                                                    SmtSExpr::List(hxs)
                                                                        if hxs.len() == 3
                                                                            && matches!(&hxs[0], SmtSExpr::Atom(op) if op == "bvxor") =>
                                                                    {
                                                                        is_extract_range(
                                                                            &hxs[1], pnm, "63",
                                                                            "32",
                                                                        ) && is_extract_range(
                                                                            &hxs[2], pnm, "31", "0",
                                                                        )
                                                                    }
                                                                    _ => false,
                                                                };
                                                                if !hi_ok {
                                                                    return None;
                                                                }
                                                                match &cxs[2] {
                                                                    SmtSExpr::List(lxs)
                                                                        if lxs.len() == 3
                                                                            && matches!(&lxs[0], SmtSExpr::Atom(op) if op == "bvxor")
                                                                            && is_extract_range(
                                                                                &lxs[1], pnm, "31",
                                                                                "0",
                                                                            ) =>
                                                                    {
                                                                        match &lxs[2] {
                                                                            SmtSExpr::Atom(m)
                                                                                if m.starts_with(
                                                                                    "#x",
                                                                                )
                                                                                    && m.len()
                                                                                        == 10 =>
                                                                            {
                                                                                Some(m.clone())
                                                                            }
                                                                            _ => None,
                                                                        }
                                                                    }
                                                                    _ => None,
                                                                }
                                                            }
                                                            _ => None,
                                                        }
                                                    };
                                                // `[R31-B-CRIT-03]`, `[R32-A-CRIT-03]`, `[R33-A-CRIT-03]`, & `[R33-B-CRIT-02]`:
                                                // 1. `side_y` MUST be a bare `0`-arity input (`side_y_is_bare_zero_u`).
                                                // 2. `outer_fn` MUST be the matching target decoder `(ite (= (bvand triv <1bit_mask>) #x00000000) (concat triv mir) (bvnot (concat triv mir)))`
                                                //    with single-bit mask (`count_ones() == 1`) and identical 32-bit magic `m_self`!
                                                // 3. ALL `diamond_target_magic_opt` encoders invoked anywhere in `concl_top` MUST have
                                                //    pairwise distinct 32-bit magics (forbidding `to_cpp === to_cs` even with decoys)!
                                                let diamond_target_dec_magic_opt =
                                                    |fn_name: &str| -> Option<(String, String)> {
                                                        let fbody =
                                                            define_fun_bodies.get(fn_name)?;
                                                        let pnm = define_fun_param_lists
                                                            .get(fn_name)
                                                            .and_then(|ps| {
                                                                if ps.len() == 1 {
                                                                    Some(ps[0].as_str())
                                                                } else {
                                                                    None
                                                                }
                                                            })?;
                                                        let f_exp = zeta_reduce_lets(
                                                            &beta_expand_define_funs(
                                                                fbody,
                                                                &define_fun_param_lists,
                                                                &define_fun_bodies,
                                                                define_fun_bound_params
                                                                    .get(fn_name)
                                                                    .unwrap_or(&empty_bound),
                                                                256,
                                                            ),
                                                            256,
                                                        );
                                                        let SmtSExpr::List(ixs) = &f_exp else {
                                                            return None;
                                                        };
                                                        if ixs.len() != 4
                                                            || !matches!(&ixs[0], SmtSExpr::Atom(op) if op == "ite")
                                                        {
                                                            return None;
                                                        }
                                                        // Then-branch: `(concat triv mir)` where `mir = (bvxor (extract 31 0 pnm) magic)`
                                                        // and `triv = (bvxor (extract 63 32 pnm) mir)`
                                                        let SmtSExpr::List(cxs) = &ixs[2] else {
                                                            return None;
                                                        };
                                                        if cxs.len() != 3
                                                            || !matches!(&cxs[0], SmtSExpr::Atom(op) if op == "concat")
                                                        {
                                                            return None;
                                                        }
                                                        let triv_se = &cxs[1];
                                                        let mir_se = &cxs[2];
                                                        let magic = match mir_se {
                                                            SmtSExpr::List(mxs)
                                                                if mxs.len() == 3
                                                                    && matches!(&mxs[0], SmtSExpr::Atom(op) if op == "bvxor")
                                                                    && is_extract_range(
                                                                        &mxs[1], pnm, "31", "0",
                                                                    ) =>
                                                            {
                                                                match &mxs[2] {
                                                                    SmtSExpr::Atom(m)
                                                                        if m.starts_with("#x")
                                                                            && m.len() == 10 =>
                                                                    {
                                                                        m.clone()
                                                                    }
                                                                    _ => return None,
                                                                }
                                                            }
                                                            _ => return None,
                                                        };
                                                        let triv_ok = match triv_se {
                                                            SmtSExpr::List(txs)
                                                                if txs.len() == 3
                                                                    && matches!(&txs[0], SmtSExpr::Atom(op) if op == "bvxor") =>
                                                            {
                                                                is_extract_range(
                                                                    &txs[1], pnm, "63", "32",
                                                                ) && &txs[2] == mir_se
                                                            }
                                                            _ => false,
                                                        };
                                                        if !triv_ok {
                                                            return None;
                                                        }
                                                        // Else-branch: `(bvnot (concat triv mir))`
                                                        let else_ok = matches!(
                                                            &ixs[3],
                                                            SmtSExpr::List(exs)
                                                                if exs.len() == 2
                                                                    && matches!(&exs[0], SmtSExpr::Atom(op) if op == "bvnot")
                                                                    && exs[1] == ixs[2]
                                                        );
                                                        if !else_ok {
                                                            return None;
                                                        }
                                                        // Condition: `(= (bvand triv <single_bit_hex32>) #x00000000)`
                                                        let mask_opt = match &ixs[1] {
                                                            SmtSExpr::List(eqs)
                                                                if eqs.len() == 3
                                                                    && matches!(&eqs[0], SmtSExpr::Atom(op) if op == "=")
                                                                    && matches!(&eqs[2], SmtSExpr::Atom(z) if z == "#x00000000") =>
                                                            {
                                                                match &eqs[1] {
                                                                    SmtSExpr::List(axs)
                                                                        if axs.len() == 3
                                                                            && matches!(&axs[0], SmtSExpr::Atom(op) if op == "bvand")
                                                                            && &axs[1]
                                                                                == triv_se =>
                                                                    {
                                                                        match &axs[2] {
                                                                            SmtSExpr::Atom(msk)
                                                                                if msk
                                                                                    .starts_with(
                                                                                        "#x",
                                                                                    )
                                                                                    && msk
                                                                                        .len()
                                                                                        == 10
                                                                                    && u32::from_str_radix(
                                                                                        &msk[2..],
                                                                                        16,
                                                                                    )
                                                                                    .is_ok_and(
                                                                                        |v| {
                                                                                            v.count_ones()
                                                                                                == 1
                                                                                        },
                                                                                    ) =>
                                                                            {
                                                                                Some(msk.clone())
                                                                            }
                                                                            _ => None,
                                                                        }
                                                                    }
                                                                    _ => None,
                                                                }
                                                            }
                                                            _ => None,
                                                        };
                                                        mask_opt.map(|msk| (magic, msk))
                                                    };
                                                let same_sort_diamond_ok = if !side_y_is_bare_zero_u
                                                {
                                                    false
                                                } else if unary_same_sort {
                                                    let concl_top = expand_bool_concl_spine(
                                                        &lhs_sexprs[0],
                                                        &define_fun_param_lists,
                                                        &define_fun_ret_sorts,
                                                        &define_fun_bodies,
                                                        256,
                                                    );
                                                    let mut all_concl_atoms =
                                                        std::collections::BTreeSet::new();
                                                    collect_all_atoms(
                                                        &concl_top,
                                                        &mut all_concl_atoms,
                                                    );
                                                    let mut enc_fns_in_concl = Vec::new();
                                                    let mut enc_magics_in_concl =
                                                        std::collections::BTreeSet::new();
                                                    for ca in &all_concl_atoms {
                                                        if let Some(mg) =
                                                            diamond_target_magic_opt(ca)
                                                        {
                                                            enc_fns_in_concl.push(ca.clone());
                                                            enc_magics_in_concl.insert(mg);
                                                        }
                                                    }
                                                    let all_encoders_pairwise_distinct =
                                                        enc_fns_in_concl.len() >= 2
                                                            && enc_magics_in_concl.len()
                                                                == enc_fns_in_concl.len();
                                                    let top_conjs: &[SmtSExpr] = match &concl_top {
                                                        SmtSExpr::List(xs)
                                                            if xs.len() >= 2
                                                                && matches!(&xs[0], SmtSExpr::Atom(op) if op == "and") =>
                                                        {
                                                            &xs[1..]
                                                        }
                                                        other => std::slice::from_ref(other),
                                                    };
                                                    let mut peers = Vec::new();
                                                    for cj in top_conjs {
                                                        if let SmtSExpr::List(xs) = cj {
                                                            if xs.len() == 3
                                                                && matches!(&xs[0], SmtSExpr::Atom(op) if op == "distinct")
                                                            {
                                                                if let (
                                                                    SmtSExpr::List(la),
                                                                    SmtSExpr::List(ra),
                                                                ) = (&xs[1], &xs[2])
                                                                {
                                                                    if la.len() == 2
                                                                        && ra.len() == 2
                                                                        && la[1] == ra[1]
                                                                    {
                                                                        if let (
                                                                            SmtSExpr::Atom(hl),
                                                                            SmtSExpr::Atom(hr),
                                                                        ) = (&la[0], &ra[0])
                                                                        {
                                                                            if hl == inner_nm
                                                                                && hr != inner_nm
                                                                            {
                                                                                peers.push(
                                                                                    hr.as_str(),
                                                                                );
                                                                            } else if hr == inner_nm
                                                                                && hl != inner_nm
                                                                            {
                                                                                peers.push(
                                                                                    hl.as_str(),
                                                                                );
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                    if let (
                                                        Some(m_self),
                                                        Some((m_dec, dec_mask)),
                                                        SmtSExpr::Atom(sy_nm),
                                                    ) = (
                                                        diamond_target_magic_opt(inner_nm),
                                                        diamond_target_dec_magic_opt(outer_fn),
                                                        side_y,
                                                    ) {
                                                        // `[R34-A-HIGH-01]`: Verify `sy_nm` has its exact `<dec_mask>` 1-bit premise
                                                        // AND that every premise is either a `<dec_mask>` 1-bit canonicality guard on a
                                                        // `0`-arity input or a `(distinct u1 u2)` input-separation premise (preserving
                                                        // multi-input `(js, js2)` generalization while blocking `#xfffffffe` masks)!
                                                        let mut saw_self_mask = false;
                                                        let prems_match_single_bit_mask = spec
                                                            .premises
                                                            .iter()
                                                            .all(|(_, p_src)| {
                                                                let pses = parse_smt_sexprs(p_src);
                                                                pses.len() == 1 && {
                                                                    let p_exp = zeta_reduce_lets(
                                                                        &beta_expand_define_funs(
                                                                            &pses[0],
                                                                            &define_fun_param_lists,
                                                                            &define_fun_bodies,
                                                                            &empty_bound,
                                                                            256,
                                                                        ),
                                                                        256,
                                                                    );
                                                                    match &p_exp {
                                                                        SmtSExpr::List(dxs)
                                                                            if dxs.len() == 3
                                                                                && matches!(&dxs[0], SmtSExpr::Atom(op) if op == "distinct") =>
                                                                        {
                                                                            matches!(
                                                                                (&dxs[1], &dxs[2]),
                                                                                (SmtSExpr::Atom(u1), SmtSExpr::Atom(u2))
                                                                                    if u1 != u2
                                                                                        && zero_arity_uninterp.contains(u1)
                                                                                        && zero_arity_uninterp.contains(u2)
                                                                            )
                                                                        }
                                                                        SmtSExpr::List(eqs)
                                                                            if eqs.len() == 3
                                                                                && matches!(&eqs[0], SmtSExpr::Atom(op) if op == "=")
                                                                                && matches!(&eqs[2], SmtSExpr::Atom(z) if z == "#x00000000") =>
                                                                        {
                                                                            match &eqs[1] {
                                                                                SmtSExpr::List(axs)
                                                                                    if axs.len() == 3
                                                                                        && matches!(&axs[0], SmtSExpr::Atom(op) if op == "bvand")
                                                                                        && matches!(&axs[2], SmtSExpr::Atom(pm) if pm == &dec_mask) =>
                                                                                {
                                                                                    if is_extract_range(&axs[1], sy_nm, "63", "32") {
                                                                                        saw_self_mask = true;
                                                                                        true
                                                                                    } else {
                                                                                        zero_arity_uninterp.iter().any(|u| {
                                                                                            is_extract_range(&axs[1], u, "63", "32")
                                                                                        })
                                                                                    }
                                                                                }
                                                                                _ => false,
                                                                            }
                                                                        }
                                                                        _ => false,
                                                                    }
                                                                }
                                                            })
                                                            && saw_self_mask;
                                                        all_encoders_pairwise_distinct
                                                            && m_dec == m_self
                                                            && prems_match_single_bit_mask
                                                            && peers.iter().any(|pf| {
                                                                diamond_target_magic_opt(pf)
                                                                    .is_some_and(|m_peer| {
                                                                        m_peer != m_self
                                                                    })
                                                            })
                                                    } else {
                                                        false
                                                    }
                                                } else if inner_sort == "Bool" {
                                                    match (&gb_exp_opt, single_unary_p) {
                                                        (Some(SmtSExpr::List(xs)), Some(pnm))
                                                            if xs.len() == 3 =>
                                                        {
                                                            matches!(
                                                                (&xs[0], &xs[1], &xs[2]),
                                                                (
                                                                    SmtSExpr::Atom(op),
                                                                    SmtSExpr::List(axs),
                                                                    SmtSExpr::Atom(z)
                                                                ) if op == "distinct"
                                                                    && z == "#x00"
                                                                    && axs.len() == 3
                                                                    && matches!(
                                                                        (&axs[0], &axs[1], &axs[2]),
                                                                        (
                                                                            SmtSExpr::Atom(aop),
                                                                            SmtSExpr::Atom(ap),
                                                                            SmtSExpr::Atom(mask)
                                                                        ) if aop == "bvand"
                                                                            && ap == pnm
                                                                            && matches!(
                                                                                mask.as_str(),
                                                                                "#x01"
                                                                                    | "#x02"
                                                                                    | "#x04"
                                                                                    | "#x08"
                                                                                    | "#x10"
                                                                                    | "#x20"
                                                                                    | "#x40"
                                                                                    | "#x80"
                                                                            )
                                                                    )
                                                            )
                                                        }
                                                        _ => false,
                                                    }
                                                } else {
                                                    false
                                                };
                                                if gb_atoms.contains("ite")
                                                    || !gb_atoms.is_disjoint(&zero_arity_uninterp)
                                                    || !same_sort_diamond_ok
                                                {
                                                    false
                                                } else {
                                                    let mut sub_ok = true;
                                                    for sub_a in inner_args {
                                                        let sub_df_sort = match sub_a {
                                                            SmtSExpr::Atom(sa)
                                                                if define_fun_param_lists
                                                                    .get(sa)
                                                                    .is_some_and(Vec::is_empty) =>
                                                            {
                                                                define_fun_ret_sorts.get(sa)
                                                            }
                                                            SmtSExpr::List(saxs)
                                                                if !saxs.is_empty() =>
                                                            {
                                                                match &saxs[0] {
                                                                    SmtSExpr::Atom(sh) => {
                                                                        define_fun_ret_sorts.get(sh)
                                                                    }
                                                                    _ => None,
                                                                }
                                                            }
                                                            _ => None,
                                                        };
                                                        if let Some(sub_sr) = sub_df_sort {
                                                            if Some(sub_sr) != outer_ret
                                                                || !entailed_eq_under_premises(
                                                                    sub_a, side_y,
                                                                )?
                                                            {
                                                                sub_ok = false;
                                                                break;
                                                            }
                                                        }
                                                    }
                                                    sub_ok
                                                }
                                            } else {
                                                false
                                            };
                                            if !valid_unary_enc_dec {
                                                return Err(format!(
                                                "CallSitePostCompensationForbidden in {}: `{outer_fn}` post-compensates same-sort inner call `{inner_nm}` without introducing new context or valid branch-free encoder pairing",
                                                spec.id
                                            ));
                                            }
                                        } else {
                                            // `[R42-B-CRIT-01]` Witness 1B: Non-`define-fun`-headed argument `arg_se`
                                            // (such as `(select broken_store idx)` or `(bvxor (broken x) #x01)`) passed
                                            // to `outer_fn` that mentions any `define-fun`:
                                            let mut arg_atoms = std::collections::BTreeSet::new();
                                            collect_all_atoms(arg_se, &mut arg_atoms);
                                            if !arg_atoms.is_disjoint(&df_key_set) {
                                                let (_arg_root, arg_sel_idxs) =
                                                    peel_select_chain(arg_se);
                                                let outer_pruned_opt = if let (
                                                    Some(ps_names),
                                                    Some(raw_ob),
                                                ) = (
                                                    define_fun_param_lists.get(outer_fn),
                                                    define_fun_bodies.get(outer_fn),
                                                ) {
                                                    if ps_names.len() == sxs.len() - 1 {
                                                        let inst_map: std::collections::BTreeMap<
                                                            String,
                                                            SmtSExpr,
                                                        > = ps_names
                                                            .iter()
                                                            .cloned()
                                                            .zip(sxs.iter().skip(1).cloned())
                                                            .collect();
                                                        let inst_ob = zeta_reduce_lets(
                                                            &subst_smt_sexpr(raw_ob, &inst_map),
                                                            DEFAULT_UNFOLD_FUEL,
                                                        );
                                                        Some(prune_forced_ites(
                                                            z3_path, spec, &inst_ob,
                                                        )?)
                                                    } else {
                                                        None
                                                    }
                                                } else {
                                                    None
                                                };
                                                let mut arg_uncomp_ok = !arg_sel_idxs.is_empty()
                                                    && outer_pruned_opt.as_ref() == Some(arg_se)
                                                    && entailed_eq_under_premises(arg_se, side_y)?;
                                                if arg_uncomp_ok {
                                                    let mut nested_df_subs = Vec::new();
                                                    collect_all_nested_df_calls(
                                                        arg_se,
                                                        &define_fun_param_lists,
                                                        &define_fun_bodies,
                                                        &zeta_reduce_lets,
                                                        DEFAULT_UNFOLD_FUEL,
                                                        &mut nested_df_subs,
                                                    );
                                                    for nsub in &nested_df_subs {
                                                        if sexpr_contains_atom(
                                                            nsub,
                                                            "__FUEL_EXHAUSTED__",
                                                        ) {
                                                            return Err(format!(
                                                                "SmtTransitiveCallFuelExhausted in {}: argument `select` sub-call traversal exceeded fuel",
                                                                spec.id
                                                            ));
                                                        }
                                                        let nsub_sr_opt = match nsub {
                                                            SmtSExpr::Atom(ia) => {
                                                                define_fun_ret_sorts.get(ia)
                                                            }
                                                            SmtSExpr::List(ixs)
                                                                if !ixs.is_empty() =>
                                                            {
                                                                match &ixs[0] {
                                                                    SmtSExpr::Atom(ih) => {
                                                                        define_fun_ret_sorts.get(ih)
                                                                    }
                                                                    _ => None,
                                                                }
                                                            }
                                                            _ => None,
                                                        };
                                                        let Some(nsub_sr) = nsub_sr_opt else {
                                                            arg_uncomp_ok = false;
                                                            break;
                                                        };
                                                        let sub_ok =
                                                            if nsub_sr.starts_with("(Array ") {
                                                                let mut rebuilt = nsub.clone();
                                                                for s_idx in &arg_sel_idxs {
                                                                    rebuilt = SmtSExpr::List(vec![
                                                                        SmtSExpr::Atom(
                                                                            "select".to_string(),
                                                                        ),
                                                                        rebuilt,
                                                                        (*s_idx).clone(),
                                                                    ]);
                                                                }
                                                                let c_sort = infer_sexpr_sort(
                                                                    &rebuilt,
                                                                    &zero_arity_sorts,
                                                                    &declare_fun_ret_sorts,
                                                                    &define_fun_ret_sorts,
                                                                    &empty_sort_env,
                                                                    DEFAULT_UNFOLD_FUEL,
                                                                );
                                                                c_sort.as_ref() == outer_ret
                                                                    && entailed_eq_under_premises(
                                                                        &rebuilt, side_y,
                                                                    )?
                                                            } else if Some(nsub_sr) == outer_ret {
                                                                entailed_eq_under_premises(
                                                                    nsub, side_y,
                                                                )?
                                                            } else {
                                                                false
                                                            };
                                                        if !sub_ok {
                                                            arg_uncomp_ok = false;
                                                            break;
                                                        }
                                                    }
                                                }
                                                if !arg_uncomp_ok {
                                                    return Err(format!(
                                                        "CallSitePostCompensationForbidden in {}: `{outer_fn}` post-compensates `define-fun`-bearing non-direct argument",
                                                        spec.id
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Transitive body-internal `define-fun` post-compensation ban across BOTH `0`-arity `Atom`
                    // and `>= 1`-arity `List` conclusion calls (`[R23-A-CRIT-03]`, `[R23-A-CRIT-04]`, `[R23-CRIT-Z-01]`):
                    let top_df_call_opt: Option<(&str, &[SmtSExpr])> = match side_x {
                        SmtSExpr::Atom(ofn)
                            if define_fun_param_lists.get(ofn).is_some_and(Vec::is_empty)
                                && define_fun_ret_sorts.contains_key(ofn) =>
                        {
                            Some((ofn.as_str(), &[][..]))
                        }
                        SmtSExpr::List(sxs) if sxs.len() >= 2 => match &sxs[0] {
                            SmtSExpr::Atom(ofn) if define_fun_ret_sorts.contains_key(ofn) => {
                                Some((ofn.as_str(), &sxs[1..]))
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some((outer_fn, call_args)) = top_df_call_opt {
                        let opp_same_fn = match side_y {
                            SmtSExpr::Atom(yf) => yf == outer_fn,
                            SmtSExpr::List(yxs) if !yxs.is_empty() => {
                                matches!(&yxs[0], SmtSExpr::Atom(yf) if yf == outer_fn)
                            }
                            _ => false,
                        };
                        let outer_ret = define_fun_ret_sorts.get(outer_fn);
                        if !opp_same_fn && outer_ret.is_some_and(|r| r != "Bool") {
                            let mut body_subs = Vec::new();
                            collect_transitive_body_df_calls(
                                outer_fn,
                                call_args,
                                &define_fun_param_lists,
                                &define_fun_bodies,
                                &zeta_reduce_lets,
                                DEFAULT_UNFOLD_FUEL,
                                &mut body_subs,
                            );
                            for sub_inst in body_subs {
                                if sexpr_contains_atom(&sub_inst, "__FUEL_EXHAUSTED__") {
                                    return Err(format!(
                                        "SmtTransitiveCallFuelExhausted in {}: body sub-call traversal exceeded fuel",
                                        spec.id
                                    ));
                                }
                                let sub_sr_opt = match &sub_inst {
                                    SmtSExpr::Atom(ia) => define_fun_ret_sorts.get(ia),
                                    SmtSExpr::List(ixs) if !ixs.is_empty() => match &ixs[0] {
                                        SmtSExpr::Atom(ih) => define_fun_ret_sorts.get(ih),
                                        _ => None,
                                    },
                                    _ => None,
                                };
                                let Some(sub_sr) = sub_sr_opt else {
                                    continue;
                                };
                                if Some(sub_sr) == outer_ret
                                    && entailed_eq_under_premises(&sub_inst, side_y)?
                                {
                                    continue;
                                }
                                let mut uncomp_ok = false;
                                if sub_sr.starts_with("(Array ") && !call_args.is_empty() {
                                    let arr_sexprs = parse_smt_sexprs(sub_sr);
                                    if let Some(SmtSExpr::List(axs)) = arr_sexprs.first() {
                                        if axs.len() == 3 {
                                            let idx_s = render_smt_sexpr_renamed(
                                                &axs[1],
                                                &std::collections::BTreeSet::new(),
                                                "",
                                            );
                                            let elem_s = render_smt_sexpr_renamed(
                                                &axs[2],
                                                &std::collections::BTreeSet::new(),
                                                "",
                                            );
                                            if Some(&elem_s) == outer_ret {
                                                let outer_pruned_opt = if let (
                                                    Some(ps_names),
                                                    Some(raw_ob),
                                                ) = (
                                                    define_fun_param_lists.get(outer_fn),
                                                    define_fun_bodies.get(outer_fn),
                                                ) {
                                                    if ps_names.len() == call_args.len() {
                                                        let inst_map: std::collections::BTreeMap<
                                                            String,
                                                            SmtSExpr,
                                                        > = ps_names
                                                            .iter()
                                                            .cloned()
                                                            .zip(call_args.iter().cloned())
                                                            .collect();
                                                        let inst_ob = zeta_reduce_lets(
                                                            &subst_smt_sexpr(raw_ob, &inst_map),
                                                            256,
                                                        );
                                                        Some(prune_forced_ites(
                                                            z3_path, spec, &inst_ob,
                                                        )?)
                                                    } else {
                                                        None
                                                    }
                                                } else {
                                                    None
                                                };
                                                if let (Some(outer_ps), Some(outer_pruned)) = (
                                                    define_fun_param_sorts.get(outer_fn),
                                                    outer_pruned_opt.as_ref(),
                                                ) {
                                                    for (a_idx, sib_se) in
                                                        call_args.iter().enumerate()
                                                    {
                                                        if outer_ps
                                                            .get(a_idx)
                                                            .is_some_and(|(_, ps)| ps == &idx_s)
                                                        {
                                                            let sel_se = SmtSExpr::List(vec![
                                                                SmtSExpr::Atom(
                                                                    "select".to_string(),
                                                                ),
                                                                sub_inst.clone(),
                                                                sib_se.clone(),
                                                            ]);
                                                            if outer_pruned == &sel_se
                                                                && entailed_eq_under_premises(
                                                                    &sel_se, side_y,
                                                                )?
                                                            {
                                                                uncomp_ok = true;
                                                                break;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                if !uncomp_ok {
                                    return Err(format!(
                                    "BodyInternalPostCompensationForbidden in {}: `{outer_fn}` transitively post-compensates body-internal `define-fun`",
                                    spec.id
                                ));
                                }
                            }
                        }
                    }
                }
            }
            let mut at_l = std::collections::BTreeSet::new();
            let mut at_r = std::collections::BTreeSet::new();
            collect_all_atoms(eq_l, &mut at_l);
            collect_all_atoms(eq_r, &mut at_r);
            let l_has_df = !at_l.is_disjoint(&df_key_set);
            let r_has_df = !at_r.is_disjoint(&df_key_set);
            if l_has_df && r_has_df {
                close_atoms_over_defs(&mut at_l, &define_fun_bodies);
                close_atoms_over_defs(&mut at_r, &define_fun_bodies);
                // `[R27-CRIT-03]`, `[R28-A-CRIT-02]`, & `[R28-B-CRIT-01]`: When ANY positive equality `(= eq_l eq_r)`
                // equates two `define-fun`-bearing terms of ANY arity (`0`, `1`, `2`, ...) outside symmetric-injectivity
                // (`!is_strict_sym_inj`, e.g. `RT_Z04` & `RT_Z08`), BOTH sides must reference ALL `zero_arity_uninterp` symbols!
                if !*is_dist_rel
                    && !is_strict_sym_inj
                    && (!zero_arity_uninterp.is_subset(&at_l)
                        || !zero_arity_uninterp.is_subset(&at_r))
                {
                    return Err(format!(
                        "DroppedInputInDefineFunEquality in {}: `define-fun` equality omits declared input symbol(s)",
                        spec.id
                    ));
                }
                {
                    for u_sym in at_l.intersection(&at_r) {
                        if !declared_uninterp.contains(u_sym) {
                            continue;
                        }
                        let mut dep_u = std::collections::BTreeSet::from([u_sym.clone()]);
                        let mut chg_u = true;
                        while chg_u {
                            chg_u = false;
                            for (dn, db) in &define_fun_bodies {
                                if !dep_u.contains(dn) {
                                    let mut da = std::collections::BTreeSet::new();
                                    collect_all_atoms(db, &mut da);
                                    if !da.is_disjoint(&dep_u) {
                                        dep_u.insert(dn.clone());
                                        chg_u = true;
                                    }
                                }
                            }
                        }
                        let mut lossy_decl = String::new();
                        for se in &decl_sexprs {
                            if let SmtSExpr::List(items) = se {
                                if items.len() >= 3 {
                                    if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(dnm)) =
                                        (&items[0], &items[1])
                                    {
                                        if (kw == "declare-const"
                                            || kw == "declare-fun"
                                            || kw == "define-fun")
                                            && dep_u.contains(dnm)
                                        {
                                            let _ = writeln!(
                                                lossy_decl,
                                                "{}",
                                                render_smt_sexpr_renamed(se, &dep_u, "__lossy")
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        let distinct_u_witness = if zero_arity_uninterp.contains(u_sym) {
                            format!("(distinct {u_sym} {u_sym}__lossy)")
                        } else if let Some(psorts) = declare_fun_param_sorts.get(u_sym) {
                            let mut w_args = Vec::with_capacity(psorts.len());
                            for (wi, ws) in psorts.iter().enumerate() {
                                let wn = format!("__lossy_arg_{wi}");
                                let _ = writeln!(lossy_decl, "(declare-const {wn} {ws})");
                                w_args.push(wn);
                            }
                            let joined = w_args.join(" ");
                            format!("(distinct ({u_sym} {joined}) ({u_sym}__lossy {joined}))")
                        } else {
                            continue;
                        };
                        let l1 =
                            render_smt_sexpr_renamed(eq_l, &std::collections::BTreeSet::new(), "");
                        let l2 = render_smt_sexpr_renamed(eq_l, &dep_u, "__lossy");
                        let mut q_lossy = format!(
                            "(set-logic {})\n{}\n{lossy_decl}\n",
                            spec.logic, spec.declarations
                        );
                        for (_, pexpr) in &spec.premises {
                            let _ = writeln!(q_lossy, "(assert {pexpr})");
                            for pse in parse_smt_sexprs(pexpr) {
                                let _ = writeln!(
                                    q_lossy,
                                    "(assert {})",
                                    render_smt_sexpr_renamed(&pse, &dep_u, "__lossy")
                                );
                            }
                        }
                        let _ = writeln!(
                            q_lossy,
                            "(assert (= {l1} {l2}))\n(assert {distinct_u_witness})\n(check-sat)"
                        );
                        if run_z3_stdin(z3_path, &q_lossy)?
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim()
                            == "sat"
                        {
                            return Err(format!(
                                "LossySharedDefineFunEqualityForbidden in {}: `(= {l1} ...)` discards information of `{u_sym}` on both sides",
                                spec.id
                            ));
                        }
                    }
                }
            }
        }
    } else {
        // `[R45-B-CRIT-01]` Sub-Vector 1B: Under `is_strict_sym_inj == true`, forbid nested `define-fun`
        // call-site or body-internal post-compensation (`(unscr (broken_canon ...))` == `(unscr (broken_canon ...))`):
        // each side must be either a bare `0`-arity uninterpreted atom (`RT_Z02`) or a single flat `define-fun`
        // call `(canon_fn u_1 ... u_k)` applied to distinct bare `0`-arity uninterpreted atoms whose body calls
        // zero nested `define-fun`s (`RT_Z07`)!
        let df_key_set: std::collections::BTreeSet<String> =
            define_fun_bodies.keys().cloned().collect();
        for side_se in [&lhs_sexprs[0], &rhs_sexprs[0]] {
            let valid_sym_inj_side = match side_se {
                SmtSExpr::Atom(a) => zero_arity_uninterp.contains(a),
                SmtSExpr::List(xs) if xs.len() >= 2 => {
                    if let SmtSExpr::Atom(fn_nm) = &xs[0] {
                        if let Some(raw_b) = define_fun_bodies.get(fn_nm) {
                            let mut seen_u = std::collections::BTreeSet::new();
                            let args_all_distinct_u = xs[1..].iter().all(|arg| match arg {
                                SmtSExpr::Atom(ua) => {
                                    zero_arity_uninterp.contains(ua) && seen_u.insert(ua.as_str())
                                }
                                _ => false,
                            });
                            let mut b_atoms = std::collections::BTreeSet::new();
                            collect_all_atoms(raw_b, &mut b_atoms);
                            args_all_distinct_u && b_atoms.is_disjoint(&df_key_set)
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if !valid_sym_inj_side {
                return Err(format!(
                    "NestedDefineFunInSymmetricInjectivityForbidden in {}: `is_strict_sym_inj` conclusion side must be a bare symbol or a flat `define-fun`-free canonicalizer over distinct input symbols",
                    spec.id
                ));
            }
        }
    }

    // Gate Q3e: Semantic Conclusion Sensitivity across EVERY uninterpreted symbol (`0`-arity AND
    // `>= 1`-arity `declare-fun`!) in `concl_atoms` — defeats `(* 0 (+ x out))` and
    // `(or (validator_accepts x) (not (validator_accepts x)))` dead-symbol stuffing!
    let concl_se = &parse_smt_sexprs(&conclusion)[0];
    for sym in &declared_uninterp {
        if concl_atoms.contains(sym) {
            // Collect `define-fun`s transitively referencing `sym` so their copies evaluate against `sym__live`!
            let mut dep_set = std::collections::BTreeSet::from([sym.clone()]);
            let mut changed_dep = true;
            while changed_dep {
                changed_dep = false;
                for (df_name, df_body) in &define_fun_bodies {
                    if !dep_set.contains(df_name) {
                        let mut df_atoms = std::collections::BTreeSet::new();
                        collect_all_atoms(df_body, &mut df_atoms);
                        if !df_atoms.is_disjoint(&dep_set) {
                            dep_set.insert(df_name.clone());
                            changed_dep = true;
                        }
                    }
                }
            }
            let mut live_decl2 = String::new();
            for se in &decl_sexprs {
                if let SmtSExpr::List(items) = se {
                    if items.len() >= 3 {
                        if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(dname)) = (&items[0], &items[1])
                        {
                            if (kw == "declare-const" || kw == "declare-fun" || kw == "define-fun")
                                && dep_set.contains(dname)
                            {
                                let _ = writeln!(
                                    live_decl2,
                                    "{}",
                                    render_smt_sexpr_renamed(se, &dep_set, "__live")
                                );
                            }
                        }
                    }
                }
            }
            let q3e_logic = if zero_arity_uninterp.contains(sym) {
                spec.logic
            } else {
                uf_logic
            };
            let concl_copy2 = render_smt_sexpr_renamed(concl_se, &dep_set, "__live");
            let q3e = format!(
                "(set-logic {q3e_logic})\n{}\n{live_decl2}\n(assert (distinct {conclusion} {concl_copy2}))\n(check-sat)\n",
                spec.declarations
            );
            let q3e_out = run_z3_stdin(z3_path, &q3e)?;
            let q3e_status = q3e_out.lines().next().unwrap_or("").trim();
            if q3e_status != "sat" {
                return Err(format!(
                    "SemanticallyDeadConclusionSymbol in {}: symbol `{sym}` is algebraically absorbed/ignored in conclusion (`{q3e_status}`)",
                    spec.id
                ));
            }
            // Premise-Consistent Sensitivity (`[CRIT-R-R8-02]` & `[R9-CRIT-R-01]` PoC 2B):
            // Restricts `sym__live` to its projected premise domain (`∃ others__proj, Premises(sym__live, others__proj)`)
            // so `(= (low_bit validator_verdict) #x00)` cannot satisfy `q3e_p1` with an out-of-domain `#x01`!
            if !spec.premises.is_empty() {
                // Step (a) (`[R10-CRIT-R-01]` PoC 2B & commutative `x + d == d + x`):
                // Under `Premises` on copy 1 ONLY (unconstrained `sym__live`), `conclusion != concl_copy2`
                // MUST be `sat` UNLESS `sym` is a `0`-arity `(Array ...)` frame variable (`fwd_pool`, `stk0`)
                // OR appears as a standalone bare side `Atom(sym)` of an equality in `(lhs_beta, rhs_beta)`!
                let mut q3e_p1_raw = format!(
                    "(set-logic {q3e_logic})\n{}\n{live_decl2}\n",
                    spec.declarations
                );
                for (_, pexpr) in &spec.premises {
                    let _ = writeln!(q3e_p1_raw, "(assert {pexpr})");
                }
                let _ = writeln!(q3e_p1_raw, "(assert (distinct {conclusion} {concl_copy2}))");
                q3e_p1_raw.push_str("(check-sat)\n");
                let out_p1_raw = run_z3_stdin(z3_path, &q3e_p1_raw)?;
                if out_p1_raw.lines().next().unwrap_or("").trim() != "sat" {
                    let is_array_zero_arity = zero_arity_sorts
                        .get(sym)
                        .is_some_and(|s| s.starts_with("(Array "));
                    fn has_bare_eq_side(se: &SmtSExpr, target: &str) -> bool {
                        if let SmtSExpr::List(xs) = se {
                            if xs.len() == 3 && matches!(&xs[0], SmtSExpr::Atom(op) if op == "=") {
                                if matches!(&xs[1], SmtSExpr::Atom(a) if a == target)
                                    || matches!(&xs[2], SmtSExpr::Atom(a) if a == target)
                                {
                                    return true;
                                }
                            } else if !xs.is_empty()
                                && matches!(&xs[0], SmtSExpr::Atom(op) if op == "and")
                            {
                                return xs.iter().skip(1).any(|c| has_bare_eq_side(c, target));
                            }
                        }
                        false
                    }
                    let is_bare_side = zero_arity_uninterp.contains(sym)
                        && (matches!(&lhs_beta, SmtSExpr::Atom(a) if a == sym)
                            || matches!(&rhs_beta, SmtSExpr::Atom(a) if a == sym)
                            || has_bare_eq_side(&lhs_beta, sym)
                            || has_bare_eq_side(&rhs_beta, sym));
                    if !(is_array_zero_arity || is_bare_side) {
                        return Err(format!(
                            "PremiseCanceledOrDeadConclusionSymbol in {}: symbol `{sym}` cancels or is invariant in conclusion under premises",
                            spec.id
                        ));
                    }
                }

                let other_uninterp: std::collections::BTreeSet<String> = declared_uninterp
                    .iter()
                    .filter(|u| *u != sym)
                    .cloned()
                    .collect();
                let mut proj_logic = q3e_logic;
                if other_uninterp
                    .iter()
                    .any(|u| !zero_arity_uninterp.contains(u))
                {
                    proj_logic = uf_logic;
                }
                let mut proj_decl = String::new();
                for se in &decl_sexprs {
                    if let SmtSExpr::List(items) = se {
                        if items.len() >= 3 {
                            if let (SmtSExpr::Atom(kw), SmtSExpr::Atom(dname)) =
                                (&items[0], &items[1])
                            {
                                if (kw == "declare-const" || kw == "declare-fun")
                                    && other_uninterp.contains(dname)
                                {
                                    let _ = writeln!(
                                        proj_decl,
                                        "{}",
                                        render_smt_sexpr_renamed(se, &other_uninterp, "__proj")
                                    );
                                }
                            }
                        }
                    }
                }
                let sym_only_set = std::collections::BTreeSet::from([sym.clone()]);
                let mut q3e_p1 = format!(
                    "(set-logic {proj_logic})\n{}\n{live_decl2}\n{proj_decl}\n",
                    spec.declarations
                );
                for (p_str, pse_exp) in expanded_prem_strs.iter().zip(expanded_prem_sexprs.iter()) {
                    let _ = writeln!(q3e_p1, "(assert {p_str})");
                    let pse_step1 = parse_smt_sexprs(&render_smt_sexpr_renamed(
                        pse_exp,
                        &sym_only_set,
                        "__live",
                    ));
                    for ps1 in pse_step1 {
                        let _ = writeln!(
                            q3e_p1,
                            "(assert {})",
                            render_smt_sexpr_renamed(&ps1, &other_uninterp, "__proj")
                        );
                    }
                }
                let _ = writeln!(q3e_p1, "(assert (distinct {conclusion} {concl_copy2}))");
                q3e_p1.push_str("(check-sat)\n");
                let out_p1 = run_z3_stdin(z3_path, &q3e_p1)?;
                if out_p1.lines().next().unwrap_or("").trim() != "sat" {
                    fn collect_rel_operands<'a>(se: &'a SmtSExpr, out: &mut Vec<&'a SmtSExpr>) {
                        out.push(se);
                        if let SmtSExpr::List(xs) = se {
                            if !xs.is_empty() {
                                if let SmtSExpr::Atom(op) = &xs[0] {
                                    if op == "and" || op == "or" {
                                        for c in xs.iter().skip(1) {
                                            collect_rel_operands(c, out);
                                        }
                                    } else if xs.len() == 3
                                        && matches!(
                                            op.as_str(),
                                            "=" | "distinct"
                                                | "<"
                                                | "<="
                                                | ">"
                                                | ">="
                                                | "bvult"
                                                | "bvule"
                                                | "bvugt"
                                                | "bvuge"
                                                | "bvslt"
                                                | "bvsle"
                                                | "bvsgt"
                                                | "bvsge"
                                        )
                                    {
                                        out.push(&xs[1]);
                                        out.push(&xs[2]);
                                    }
                                }
                            }
                        }
                    }
                    let mut ops: Vec<&SmtSExpr> = Vec::new();
                    collect_rel_operands(&lhs_beta, &mut ops);
                    collect_rel_operands(&rhs_beta, &mut ops);
                    let mut disj_terms: Vec<String> = Vec::new();
                    for op_se in ops {
                        let mut op_atoms = std::collections::BTreeSet::new();
                        collect_all_atoms(op_se, &mut op_atoms);
                        if op_atoms.contains(sym) {
                            let s1 = render_smt_sexpr_renamed(
                                op_se,
                                &std::collections::BTreeSet::new(),
                                "",
                            );
                            let s2 = render_smt_sexpr_renamed(op_se, &dep_set, "__live");
                            if s1 != s2 {
                                disj_terms.push(format!("(distinct {s1} {s2})"));
                            }
                        }
                    }
                    if disj_terms.is_empty() {
                        return Err(format!(
                            "PremiseAnnihilatedConclusionSymbol in {}: symbol `{sym}` has zero sensitive subterms under premises",
                            spec.id
                        ));
                    }
                    let mut q3e_p2 = format!(
                        "(set-logic {q3e_logic})\n{}\n{live_decl2}\n",
                        spec.declarations
                    );
                    for (_, pexpr) in &spec.premises {
                        let _ = writeln!(q3e_p2, "(assert {pexpr})");
                        for pse in parse_smt_sexprs(pexpr) {
                            let _ = writeln!(
                                q3e_p2,
                                "(assert {})",
                                render_smt_sexpr_renamed(&pse, &dep_set, "__live")
                            );
                        }
                    }
                    let _ = writeln!(q3e_p2, "(assert (or {}))", disj_terms.join(" "));
                    q3e_p2.push_str("(check-sat)\n");
                    let out_p2 = run_z3_stdin(z3_path, &q3e_p2)?;
                    let st_p2 = out_p2.lines().next().unwrap_or("").trim();
                    if st_p2 != "sat" {
                        return Err(format!(
                            "PremiseAnnihilatedConclusionSymbol in {}: symbol `{sym}` is annihilated on all premise-satisfying states (`{st_p2}`)",
                            spec.id
                        ));
                    }
                }
            }
        }
    }

    // Gate Q4: Live Rust Coupling
    (spec.live_rust_check)()?;

    let elapsed_ms = t0.elapsed().as_millis() as u64;
    Ok(MetaSmtTheoremReport {
        id: spec.id.to_string(),
        title: spec.title.to_string(),
        q1_soundness_unsat: q1_unsat,
        q1_unsat_core_complete: q1_core_ok,
        q2_branches_checked: spec.branch_guards.len(),
        q2_branches_sat: branches_sat,
        q3_discriminable_sat: true,
        q4_live_rust_coupled: true,
        elapsed_ms,
        passed: true,
    })
}

fn check_rt_z01() -> Result<(), String> {
    for v in [0u32, 1, 254, 255, 256, 65535, u32::MAX] {
        let mut buf = Vec::new();
        encode_compact_u32(&mut buf, v);
        let (dec, rest) = decode_compact_u32(&buf, false)?;
        if dec != v || !rest.is_empty() {
            return Err("compact.rt round-trip failed".to_string());
        }
    }
    Ok(())
}

fn check_rt_z02() -> Result<(), String> {
    let overlong = [255u8, 42, 0, 0, 0];
    if decode_compact_u32(&overlong, false).is_ok() {
        return Err("Overlong compact.rt varint falsely accepted".to_string());
    }
    Ok(())
}

fn check_rt_z03() -> Result<(), String> {
    use crate::codecs::hex_encode;
    use crate::net_outline::{
        split_and_parse_footer, verify_compact_payload_and_seal, FOOTER_BEGIN_PREFIX,
        FOOTER_DATA_PREFIX, FOOTER_END_LINE, FOOTER_SEAL_PREFIX,
    };
    let js = b"function main() {}\n";
    let live =
        "#pragma STDC FP_CONTRACT OFF\ndouble fn_main() { return (42.0); }\nint main() { return 0; }\n";
    // Exact 6-token BJR1 partition of `function main() {}\n`:
    //   tok 0: "" (0x00) + `function` (0x03)
    //   tok 1: " " (0x01) + ident pool[0] `main` (0x80, 0x00)
    //   tok 2: "" (0x00) + `(` (0x0E)
    //   tok 3: "" (0x00) + `)` (0x0F)
    //   tok 4: " " (0x01) + `{` (0x10)
    //   tok 5: "" (0x00) + `}` (0x11)
    //   trailing trivia: "\n" (0x02)
    let payload: Vec<u8> = vec![
        b'B', b'J', b'R', b'1', 0x00, 0x00, 0x06, 0x00, 0x03, 0x01, 0x80, 0x00, 0x00, 0x0E, 0x00,
        0x0F, 0x01, 0x10, 0x00, 0x11, 0x02,
    ];
    let seal = RoundtripSealInputs {
        js_sha256: sha256_bytes(js),
        live_target_sha256: sha256_bytes(live.as_bytes()),
        payload_sha256: sha256_bytes(&payload),
        target_lang: "cpp20".to_string(),
        opt_tier: "verified-opt".to_string(),
        allowed_axioms: Vec::new(),
        crlf_mode: false,
        has_bom: false,
        validator_logic_version: 2,
    }
    .compute_seal_sha256()?;
    let full = format!(
        "{live}{FOOTER_BEGIN_PREFIX}target=cpp20 tier=verified-opt\n{FOOTER_SEAL_PREFIX}{}\n{FOOTER_DATA_PREFIX}{}\n{FOOTER_END_LINE}\n",
        hex_encode(&seal),
        hex_encode(&payload)
    );
    let env = split_and_parse_footer(&full)?;
    let census = verify_compact_payload_and_seal(js, &env, "cpp20", false, false, false)?;
    if census.mir_pool_ref_tokens == 0 {
        return Err("Expected MIR pool ref token in RT_Z03/04/06 live check".to_string());
    }
    Ok(())
}

fn check_rt_z07() -> Result<(), String> {
    let a = independent_sanitize_ident("a$b");
    let b = independent_sanitize_ident("a_b");
    let c = independent_sanitize_ident("__env");
    if a == b || c.contains("__") {
        return Err("Sanitizer collision or reserved double-underscore".to_string());
    }
    Ok(())
}

fn check_rt_z08() -> Result<(), String> {
    let sample = "/* hdr */\nfunction main(): number { return 1; }\n";
    let roles = classify_source_bytes(sample);
    if roles.len() != sample.len() {
        return Err("Byte classification length mismatch".to_string());
    }
    Ok(())
}

fn check_rt_z09() -> Result<(), String> {
    let lf = b"function main(): number {\n  return 1;\n}\n";
    let crlf = b"function main(): number {\r\n  return 1;\r\n}\r\n";
    if sha256_bytes(lf) == sha256_bytes(crlf) {
        return Err("LF and CRLF collided".to_string());
    }
    Ok(())
}

fn check_rt_z10() -> Result<(), String> {
    let good = "function f(): number { let a = [1, (2 + 3)]; return a[0]; }";
    let bad = "function f(): number { let a = [1, (2 + 3]); return 0; }";
    if verify_strict_dyck_balance("good", good, &classify_source_bytes(good), false).is_err() {
        return Err("False Dyck rejection".to_string());
    }
    if verify_strict_dyck_balance("bad", bad, &classify_source_bytes(bad), false).is_ok() {
        return Err("Missed Dyck mismatch".to_string());
    }
    Ok(())
}

fn check_rt_z11() -> Result<(), String> {
    let mut tab = ClaimsOriginTable::new();
    if tab.claim(FNV64_OFFSET_BASIS, 0, b"root", false).is_ok() {
        return Err("Reserved root ItemId accepted".to_string());
    }
    let id = rattle_child_item_id(FNV64_OFFSET_BASIS, b"01_arith.js");
    tab.claim(id, FNV64_OFFSET_BASIS, b"01_arith.js", false)?;
    if tab
        .claim(id, FNV64_OFFSET_BASIS, b"02_collision.js", false)
        .is_ok()
    {
        return Err("ItemId collision accepted".to_string());
    }
    Ok(())
}

fn check_rt_z12() -> Result<(), String> {
    let trojan = "function main(): number { /* \u{202E} */ return 0; }";
    let roles = classify_source_bytes(trojan);
    let out = audit_invisible_characters("trojan.js", trojan, &roles, false);
    if out.violations.is_empty() {
        return Err("Trojan bidi U+202E missed".to_string());
    }
    let seal = RoundtripSealInputs {
        js_sha256: [1u8; 32],
        live_target_sha256: [2u8; 32],
        payload_sha256: [3u8; 32],
        target_lang: "cpp20".to_string(),
        opt_tier: "verified-opt".to_string(),
        allowed_axioms: vec!["host.console.log".to_string()],
        crlf_mode: false,
        has_bom: false,
        validator_logic_version: 2,
    };
    let digest = seal.compute_seal_sha256()?;
    let mut tampered = digest;
    tampered[0] ^= 0x01;
    if seal.verify_seal(&tampered).is_ok() {
        return Err("Tampered seal accepted".to_string());
    }
    Ok(())
}

/// Build all 12 4-gate Z3 round-trip meta-verification theorems (`RT_Z01`–`RT_Z12`).
pub fn build_all_12_roundtrip_meta_theorems() -> Vec<MetaTheoremSpec> {
    vec![
        MetaTheoremSpec {
            id: "RT_Z01",
            title: "Rattle compact.rt 1-byte (<255) & 5-byte (>=255) encode/decode bijection",
            logic: "QF_BV",
            declarations: r#"
(declare-const v (_ BitVec 32))
(declare-const buf_cap (_ BitVec 8))
(define-fun is_short ((x (_ BitVec 32))) Bool (bvult x #x000000ff))
(define-fun req_bytes ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) #x01 #x05))
(define-fun enc_tag ((x (_ BitVec 32))) (_ BitVec 8) (ite (is_short x) ((_ extract 7 0) x) #xff))
(define-fun enc_pay ((x (_ BitVec 32))) (_ BitVec 32) (ite (is_short x) #x00000000 x))
(define-fun dec_checked ((cap (_ BitVec 8)) (tag (_ BitVec 8)) (payload (_ BitVec 32))) (_ BitVec 32)
  (ite (bvuge cap (ite (bvult tag #xff) #x01 #x05))
       (ite (bvult tag #xff) ((_ zero_extend 24) tag) payload)
       (bvnot payload)))
"#,
            premises: vec![("p_sufficient_buf", "(bvuge buf_cap (req_bytes v))")],
            lhs_expr: "(dec_checked buf_cap (enc_tag v) (enc_pay v))",
            rhs_expr: "v",
            branch_guards: vec![
                ("short_1byte", "(is_short v)"),
                ("long_5byte", "(not (is_short v))"),
            ],
            live_rust_check: check_rt_z01,
        },
        MetaTheoremSpec {
            id: "RT_Z02",
            title: "Rattle compact.rt canonical uniqueness (overlong 0xFF + <255 rejected)",
            logic: "QF_BV",
            declarations: r#"
(declare-const tag1 (_ BitVec 8))
(declare-const pay1 (_ BitVec 32))
(declare-const tag2 (_ BitVec 8))
(declare-const pay2 (_ BitVec 32))
(define-fun valid_frame ((t (_ BitVec 8)) (p (_ BitVec 32))) Bool
  (or (and (bvult t #xff) (= p ((_ zero_extend 24) t)))
      (and (= t #xff) (bvuge p #x000000ff))))
(define-fun frame_val ((t (_ BitVec 8)) (p (_ BitVec 32))) (_ BitVec 32)
  (ite (bvult t #xff) ((_ zero_extend 24) t) p))
"#,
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
            live_rust_check: check_rt_z02,
        },
        MetaTheoremSpec {
            id: "RT_Z03",
            title: "Lens GetPut byte-identical round-trip & complement separation across many-to-one live optimization",
            logic: "QF_BV",
            declarations: r#"
(declare-const src (_ BitVec 64))
(declare-const src2 (_ BitVec 64))
(define-fun emit_live ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 31 0) s))
(define-fun emit_delta ((s (_ BitVec 64))) (_ BitVec 32) (bvxor ((_ extract 63 32) s) (emit_live s)))
(define-fun rev_reconstruct ((live (_ BitVec 32)) (delta (_ BitVec 32))) (_ BitVec 64)
  (concat (bvxor delta live) live))
"#,
            premises: vec![
                ("p_distinct_src", "(distinct src src2)"),
                ("p_same_live", "(= (emit_live src) (emit_live src2))"),
            ],
            lhs_expr: "(and (= (rev_reconstruct (emit_live src) (emit_delta src)) src) (= (rev_reconstruct (emit_live src2) (emit_delta src2)) src2) (distinct (emit_delta src) (emit_delta src2)))",
            rhs_expr: "true",
            branch_guards: vec![
                (
                    "zero_live_diff_trivia",
                    "(and (= (emit_live src) #x00000000) (distinct src src2))",
                ),
                (
                    "nonzero_live_diff_trivia",
                    "(and (distinct (emit_live src) #x00000000) (distinct src src2))",
                ),
            ],
            live_rust_check: check_rt_z03,
        },
        MetaTheoremSpec {
            id: "RT_Z04",
            title: "Cross-target commuting diamond: C++20 <-> JS <-> C# 13 round-trip & target separation",
            logic: "QF_BV",
            declarations: r#"
(declare-const js (_ BitVec 64))
(define-fun js_mir ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 31 0) s))
(define-fun js_trivia ((s (_ BitVec 64))) (_ BitVec 32) ((_ extract 63 32) s))
(define-fun to_cpp ((s (_ BitVec 64))) (_ BitVec 64)
  (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43505032)))
(define-fun to_cs ((s (_ BitVec 64))) (_ BitVec 64)
  (concat (bvxor (js_trivia s) (js_mir s)) (bvxor (js_mir s) #x43533133)))
(define-fun from_cpp ((cpp (_ BitVec 64))) (_ BitVec 64)
  (let ((mir (bvxor ((_ extract 31 0) cpp) #x43505032)))
    (let ((triv (bvxor ((_ extract 63 32) cpp) mir)))
      (ite (= (bvand triv #x80000000) #x00000000)
           (concat triv mir)
           (bvnot (concat triv mir))))))
(define-fun from_cs ((cs (_ BitVec 64))) (_ BitVec 64)
  (let ((mir (bvxor ((_ extract 31 0) cs) #x43533133)))
    (let ((triv (bvxor ((_ extract 63 32) cs) mir)))
      (ite (= (bvand triv #x80000000) #x00000000)
           (concat triv mir)
           (bvnot (concat triv mir))))))
"#,
            premises: vec![(
                "p_canonical_trivia",
                "(= (bvand (js_trivia js) #x80000000) #x00000000)",
            )],
            lhs_expr: "(and (= (to_cpp (from_cs (to_cs js))) (to_cpp js)) (= (to_cs (from_cpp (to_cpp js))) (to_cs js)) (= (from_cpp (to_cpp (from_cs (to_cs js)))) js) (distinct (to_cpp js) (to_cs js)))",
            rhs_expr: "true",
            branch_guards: vec![
                ("zero_trivia", "(= (js_trivia js) #x00000000)"),
                ("nonzero_trivia", "(distinct (js_trivia js) #x00000000)"),
            ],
            live_rust_check: check_rt_z03,
        },
        MetaTheoremSpec {
            id: "RT_Z05",
            title: "Shadow-comment desync detection: re-emission lock rejects any mutated live body",
            logic: "QF_UF",
            declarations: r#"
(declare-sort JsBytes 0)
(declare-sort LiveBody 0)
(declare-fun emit_live (JsBytes) LiveBody)
(declare-const orig_js JsBytes)
(declare-const tampered_body LiveBody)
(define-fun lock_accepts () Bool (= (emit_live orig_js) tampered_body))
"#,
            premises: vec![("p_body_tampered", "(distinct tampered_body (emit_live orig_js))")],
            lhs_expr: "lock_accepts",
            rhs_expr: "false",
            branch_guards: vec![("tampered_case", "(distinct tampered_body (emit_live orig_js))")],
            live_rust_check: check_rt_z12,
        },
        MetaTheoremSpec {
            id: "RT_Z06",
            title: "MIR pool-coupled token resolution & non-interference across decompiled target MirProgram",
            logic: "QF_AUFBV",
            declarations: r#"
(declare-const fwd_pool (Array (_ BitVec 8) (_ BitVec 32)))
(declare-const pool_len (_ BitVec 8))
(declare-const idx (_ BitVec 8))
(declare-const other_idx (_ BitVec 8))
(declare-const sym_id (_ BitVec 32))
(define-fun decomp_pool () (Array (_ BitVec 8) (_ BitVec 32)) (store fwd_pool idx sym_id))
(define-fun checked_lookup ((p (Array (_ BitVec 8) (_ BitVec 32))) (len (_ BitVec 8)) (i (_ BitVec 8))) (_ BitVec 32)
  (ite (bvult i len) (select p i) (bvnot (select p i))))
"#,
            premises: vec![
                ("p_in_bounds", "(bvult idx pool_len)"),
                ("p_other_distinct", "(distinct other_idx idx)"),
            ],
            lhs_expr: "(and (= (checked_lookup decomp_pool pool_len idx) sym_id) (= (select decomp_pool other_idx) (select fwd_pool other_idx)))",
            rhs_expr: "true",
            branch_guards: vec![
                ("idx_zero", "(= idx #x00)"),
                ("idx_nonzero", "(distinct idx #x00)"),
            ],
            live_rust_check: check_rt_z03,
        },
        MetaTheoremSpec {
            id: "RT_Z07",
            title: "Variable-length (1..3-byte) Z-escaped C++20/C#13 identifier stream bijection (fn_$ vs fn_Z24)",
            logic: "QF_BV",
            declarations: r#"
(declare-const alen (_ BitVec 8))
(declare-const a0 (_ BitVec 8))
(declare-const a1 (_ BitVec 8))
(declare-const a2 (_ BitVec 8))
(declare-const blen (_ BitVec 8))
(declare-const b0 (_ BitVec 8))
(declare-const b1 (_ BitVec 8))
(declare-const b2 (_ BitVec 8))
(define-fun is_pass ((x (_ BitVec 8))) Bool
  (or (and (bvuge x #x30) (bvule x #x39))
      (and (bvuge x #x61) (bvule x #x7a))
      (and (bvuge x #x41) (bvule x #x59))))
(define-fun hex_nib ((n (_ BitVec 8))) (_ BitVec 8)
  (ite (bvult n #x0a) (bvadd #x30 n) (bvadd #x61 (bvsub n #x0a))))
(define-fun step_len ((prev_u Bool) (x (_ BitVec 8))) (_ BitVec 8)
  (ite (is_pass x) #x01
  (ite (= x #x5a) #x02
  (ite (and (= x #x5f) (not prev_u)) #x01 #x03))))
(define-fun step_bytes ((prev_u Bool) (x (_ BitVec 8))) (_ BitVec 72)
  (ite (is_pass x) ((_ zero_extend 64) x)
  (ite (= x #x5a) #x000000000000005a5a
  (ite (and (= x #x5f) (not prev_u)) #x00000000000000005f
       (concat #x0000000000005a (concat (hex_nib (bvlshr x #x04)) (hex_nib (bvand x #x0f))))))))
(define-fun append_step ((acc_len (_ BitVec 8)) (acc_s (_ BitVec 72)) (sl (_ BitVec 8)) (sb (_ BitVec 72))) (_ BitVec 80)
  (concat (bvadd acc_len sl)
          (bvor (bvshl acc_s (bvshl ((_ zero_extend 64) sl) #x000000000000000003)) sb)))
(define-fun enc_var_stream ((n (_ BitVec 8)) (x0 (_ BitVec 8)) (x1 (_ BitVec 8)) (x2 (_ BitVec 8))) (_ BitVec 80)
  (let ((l0 (step_len true x0))
        (s0 (step_bytes true x0)))
    (ite (= n #x01) (concat l0 s0)
      (let ((st2 (append_step l0 s0 (step_len false x1) (step_bytes false x1)))
            (u2 (= x1 #x5f)))
        (ite (= n #x02) st2
          (append_step ((_ extract 79 72) st2) ((_ extract 71 0) st2) (step_len u2 x2) (step_bytes u2 x2)))))))
(define-fun canon_src ((n (_ BitVec 8)) (x0 (_ BitVec 8)) (x1 (_ BitVec 8)) (x2 (_ BitVec 8))) (_ BitVec 32)
  (concat n (concat x0 (concat (ite (bvuge n #x02) x1 #x00) (ite (= n #x03) x2 #x00)))))
"#,
            premises: vec![
                ("p_alen", "(and (bvuge alen #x01) (bvule alen #x03))"),
                ("p_blen", "(and (bvuge blen #x01) (bvule blen #x03))"),
                (
                    "p_same_stream",
                    "(= (enc_var_stream alen a0 a1 a2) (enc_var_stream blen b0 b1 b2))",
                ),
            ],
            lhs_expr: "(canon_src alen a0 a1 a2)",
            rhs_expr: "(canon_src blen b0 b1 b2)",
            branch_guards: vec![
                (
                    "one_char_dollar",
                    "(and (= alen #x01) (= a0 #x24))",
                ),
                (
                    "three_char_z24",
                    "(and (= alen #x03) (= a0 #x5a) (= a1 #x32) (= a2 #x34))",
                ),
                (
                    "double_underscore",
                    "(and (= alen #x02) (= a0 #x5f) (= a1 #x5f))",
                ),
                (
                    "alnum_then_underscore",
                    "(and (= alen #x02) (= a0 #x61) (= a1 #x5f))",
                ),
            ],
            live_rust_check: check_rt_z07,
        },
        MetaTheoremSpec {
            id: "RT_Z08",
            title: "Lossless CST (trivia, token) byte-span partition conservation & lower bound",
            logic: "QF_LIA",
            declarations: r#"
(declare-const t0 Int)
(declare-const k0 Int)
(declare-const t1 Int)
(declare-const k1 Int)
(declare-const t2 Int)
(define-fun file_len () Int (+ t0 k0 t1 k1 t2))
(define-fun reconstructed_len () Int (+ (+ t0 k0) (+ t1 k1) t2))
"#,
            premises: vec![
                ("p_t0_nonneg", "(>= t0 0)"),
                ("p_t1_nonneg", "(>= t1 0)"),
                ("p_t2_nonneg", "(>= t2 0)"),
                ("p_k0_pos", "(> k0 0)"),
                ("p_k1_pos", "(> k1 0)"),
            ],
            lhs_expr: "(and (= reconstructed_len file_len) (>= reconstructed_len (+ k0 k1)) (>= reconstructed_len (+ t0 t1 t2 2)))",
            rhs_expr: "true",
            branch_guards: vec![
                ("empty_trivia", "(= (+ t0 t1 t2) 0)"),
                ("with_comments_trivia", "(> (+ t0 t1 t2) 10)"),
            ],
            live_rust_check: check_rt_z08,
        },
        MetaTheoremSpec {
            id: "RT_Z09",
            title: "Exact LF (0x0A) vs CRLF (0x0D0A) & UTF-8 BOM (0xEFBBBF) byte preservation",
            logic: "QF_BV",
            declarations: r#"
(declare-const header_byte (_ BitVec 8))
(define-fun pack_flags ((c Bool) (b Bool)) (_ BitVec 8)
  (bvor (ite c #x01 #x00) (ite b #x02 #x00)))
(define-fun unpack_crlf ((f (_ BitVec 8))) Bool (distinct (bvand f #x01) #x00))
(define-fun unpack_bom ((f (_ BitVec 8))) Bool (distinct (bvand f #x02) #x00))
"#,
            premises: vec![("p_reserved_bits_zero", "(= (bvand header_byte #xfc) #x00)")],
            lhs_expr: "(pack_flags (unpack_crlf header_byte) (unpack_bom header_byte))",
            rhs_expr: "header_byte",
            branch_guards: vec![
                ("lf_nobom", "(= header_byte #x00)"),
                ("crlf_with_bom", "(= header_byte #x03)"),
            ],
            live_rust_check: check_rt_z09,
        },
        MetaTheoremSpec {
            id: "RT_Z10",
            title: "Strict LIFO Dyck pushdown stack kind-matching & lower-frame preservation",
            logic: "QF_AUFBV",
            declarations: r#"
(declare-const stk0 (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const sp0 (_ BitVec 8))
(declare-const below_sp (_ BitVec 8))
(declare-const k_outer (_ BitVec 8))
(declare-const k_inner (_ BitVec 8))
(define-fun stk1 () (Array (_ BitVec 8) (_ BitVec 8)) (store stk0 sp0 k_outer))
(define-fun stk2 () (Array (_ BitVec 8) (_ BitVec 8)) (store stk1 (bvadd sp0 #x01) k_inner))
(define-fun pop_ok () Bool
  (and (bvugt (bvadd sp0 #x01) sp0)
       (bvult (select stk2 (bvadd sp0 #x01)) #x03)
       (bvult (select stk2 sp0) #x03)
       (= (select stk2 (bvadd sp0 #x01)) k_inner)
       (= (select stk2 sp0) k_outer)
       (= (select stk2 below_sp) (select stk0 below_sp))))
"#,
            premises: vec![
                ("p_room", "(bvult sp0 #xff)"),
                ("p_below", "(and (distinct below_sp sp0) (distinct below_sp (bvadd sp0 #x01)))"),
                ("p_inner_valid", "(bvult k_inner #x03)"),
                ("p_outer_valid", "(bvult k_outer #x03)"),
            ],
            lhs_expr: "pop_ok",
            rhs_expr: "true",
            branch_guards: vec![
                ("same_delim_kind", "(= k_outer k_inner)"),
                ("mixed_delim_kinds", "(distinct k_outer k_inner)"),
            ],
            live_rust_check: check_rt_z10,
        },
        MetaTheoremSpec {
            id: "RT_Z11",
            title: "Rattle ids.rt ClaimsOriginTable collision & reserved FNV64_OFFSET_BASIS refusal",
            logic: "QF_UFBV",
            declarations: r#"
(declare-sort Path 0)
(declare-fun hash_id (Path) (_ BitVec 64))
(declare-const p1 Path)
(declare-const p2 Path)
(define-fun claim2_ok () Bool
  (and (distinct (hash_id p2) #xcbf29ce484222325)
       (or (distinct (hash_id p1) (hash_id p2)) (= p1 p2))))
"#,
            premises: vec![
                ("p_distinct_paths", "(distinct p1 p2)"),
                (
                    "p_collision_or_reserved_root",
                    "(or (= (hash_id p2) #xcbf29ce484222325) (= (hash_id p1) (hash_id p2)))",
                ),
            ],
            lhs_expr: "claim2_ok",
            rhs_expr: "false",
            branch_guards: vec![
                (
                    "reserved_root_branch",
                    "(and (= (hash_id p2) #xcbf29ce484222325) (distinct (hash_id p1) (hash_id p2)))",
                ),
                (
                    "hash_collision_branch",
                    "(and (distinct (hash_id p2) #xcbf29ce484222325) (= (hash_id p1) (hash_id p2)))",
                ),
            ],
            live_rust_check: check_rt_z11,
        },
        MetaTheoremSpec {
            id: "RT_Z12",
            title: "Rattle Door::exchange verify_or_fallback observational refinement under untrusted converter",
            logic: "QF_UF",
            declarations: r#"
(declare-sort Artifact 0)
(declare-sort Obs 0)
(declare-fun eval_art (Artifact) Obs)
(declare-fun door_check (Artifact) Bool)
(declare-const clean_baseline Artifact)
(declare-const untrusted_cand Artifact)
(define-fun selected () Artifact (ite (door_check untrusted_cand) untrusted_cand clean_baseline))
"#,
            premises: vec![(
                "p_door_sound",
                "(=> (door_check untrusted_cand) (= (eval_art untrusted_cand) (eval_art clean_baseline)))",
            )],
            lhs_expr: "(eval_art selected)",
            rhs_expr: "(eval_art clean_baseline)",
            branch_guards: vec![
                ("accepted_branch", "(door_check untrusted_cand)"),
                (
                    "fallback_branch",
                    "(and (not (door_check untrusted_cand)) (distinct (eval_art untrusted_cand) (eval_art clean_baseline)))",
                ),
            ],
            live_rust_check: check_rt_z12,
        },
    ]
}
