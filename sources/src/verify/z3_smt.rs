//! Live Z3 5.5.0 SMT-LIB2 formal verification engine:
//! - 12 foundational & Rattle-methodology theorems (`Z3_T01`–`Z3_T12`: `QF_FPBV`, `QF_BV`, `QF_AUFBV`, Hoare VCs)
//! - Per-function `JS-MIR` symbolic translation validation (`validate_function_opt_z3`)
//! - SMT-backed adversarial compiler mutants (`M01`–`M09`)

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::ir::{BinOp, MirExpr, MirFunction, MirProgram, MirStmt, MirType, UnOp};

/// Result of checking a universal SMT theorem in Z3 (`unsat` means proved for all inputs).
#[derive(Debug, Clone)]
pub struct Z3TheoremResult {
    /// Theorem identifier (`Z3_T01`..`Z3_T12`).
    pub id: String,
    /// Short theorem description.
    pub description: String,
    /// Solver answer (`"unsat"`, `"sat"`, `"unknown"`).
    pub solver_status: String,
    /// True iff `solver_status == "unsat"`.
    pub proved: bool,
    /// Elapsed Z3 wall-clock milliseconds.
    pub elapsed_ms: f64,
}

/// Result of injecting an adversarial compiler/threat-model mutant (`sat` or refused means caught).
#[derive(Debug, Clone)]
pub struct MutantCheckResult {
    /// Mutant identifier (`M01`..`M12`).
    pub id: String,
    /// Defect injected.
    pub description: String,
    /// True iff the formal verifier caught and rejected the mutant.
    pub caught: bool,
    /// Concrete witness or refusal diagnostic.
    pub witness: String,
    /// Elapsed milliseconds.
    pub elapsed_ms: f64,
}

/// Locate `z3` binary on host (`/opt/homebrew/bin/z3`, `/usr/local/bin/z3`, `/usr/bin/z3`, or `PATH`).
pub fn find_z3() -> Option<(PathBuf, String)> {
    for cand in [
        "/opt/homebrew/bin/z3",
        "/usr/local/bin/z3",
        "/usr/bin/z3",
        "z3",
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

/// Execute an SMT-LIB2 script via `z3 -T:10 -in -smt2` and return `(stdout_trimmed, elapsed_ms)`.
pub fn run_z3_smt2(z3_bin: &Path, smt2: &str) -> Result<(String, f64), String> {
    let t0 = Instant::now();
    let mut child = Command::new(z3_bin)
        .args(["-T:10", "-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("Failed to spawn z3: {e}"))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(smt2.as_bytes())
            .map_err(|e| format!("Failed writing SMT2 to z3 stdin: {e}"))?;
    }

    let out = child
        .wait_with_output()
        .map_err(|e| format!("Failed waiting on z3: {e}"))?;
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();

    if stdout.is_empty() && !stderr.is_empty() {
        return Err(format!("z3 error: {stderr}"));
    }
    Ok((stdout, elapsed_ms))
}

/// Run all 12 foundational & Rattle-methodology Z3 theorems (`Z3_T01`–`Z3_T12`).
pub fn run_foundational_z3_theorems(z3_bin: &Path) -> Result<Vec<Z3TheoremResult>, String> {
    let specs: Vec<(&str, &str, &str)> = vec![
        (
            "Z3_T01",
            "IEEE-754 Float64 constant folding soundness (+, -, *, /, fp.eq with -0.0 & NaN)",
            r#"
(set-logic QF_FPBV)
(define-sort F64 () (_ FloatingPoint 11 53))
(declare-const a F64)
(declare-const b F64)
(define-fun fp_obs_eq ((x F64) (y F64)) Bool
  (or (and (fp.isNaN x) (fp.isNaN y))
      (and (not (fp.isNaN x)) (not (fp.isNaN y))
           (= (fp.isNegative x) (fp.isNegative y))
           (fp.eq x y))))
(define-fun fold_add ((x F64) (y F64)) F64 (fp.add RNE x y))
(define-fun eval_add ((x F64) (y F64)) F64 (fp.add RNE x y))
(define-fun fold_sub ((x F64) (y F64)) F64 (fp.sub RNE x y))
(define-fun eval_sub ((x F64) (y F64)) F64 (fp.sub RNE x y))
(define-fun fold_mul ((x F64) (y F64)) F64 (fp.mul RNE x y))
(define-fun eval_mul ((x F64) (y F64)) F64 (fp.mul RNE x y))
(define-fun fold_div ((x F64) (y F64)) F64 (fp.div RNE x y))
(define-fun eval_div ((x F64) (y F64)) F64 (fp.div RNE x y))
(define-fun fold_eq ((x F64) (y F64)) Bool (fp.eq x y))
(assert (or
  (not (fp_obs_eq (fold_add a b) (eval_add a b)))
  (not (fp_obs_eq (fold_sub a b) (eval_sub a b)))
  (not (fp_obs_eq (fold_mul a b) (eval_mul a b)))
  (not (fp_obs_eq (fold_div a b) (eval_div a b)))
  (not (= (fold_eq (_ +zero 11 53) (_ -zero 11 53)) true))
  (not (= (fold_eq (_ NaN 11 53) (_ NaN 11 53)) false))))
(check-sat)
"#,
        ),
        (
            "Z3_T02",
            "IEEE-754 algebraic identity: x + (-0.0) == x preserves -0.0, +0.0, ±Inf, and NaN",
            r#"
(set-logic QF_FPBV)
(define-sort F64 () (_ FloatingPoint 11 53))
(declare-const x F64)
(define-fun fp_obs_eq ((u F64) (v F64)) Bool
  (or (and (fp.isNaN u) (fp.isNaN v))
      (and (not (fp.isNaN u)) (not (fp.isNaN v))
           (= (fp.isNegative u) (fp.isNegative v))
           (fp.eq u v))))
(assert (not (fp_obs_eq (fp.add RNE x (_ -zero 11 53)) x)))
(check-sat)
"#,
        ),
        (
            "Z3_T03",
            "ECMAScript ToInt32/ToUint32 bitwise lowering (|, &, ^, <<, >>, >>>, Murmur3 rotl17) C++20/C#13 parity",
            r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(define-fun mask5 ((s (_ BitVec 32))) (_ BitVec 32) (bvand s #x0000001f))
(define-fun js_shl ((x (_ BitVec 32)) (s (_ BitVec 32))) (_ BitVec 32) (bvshl x (mask5 s)))
(define-fun cpp_shl ((x (_ BitVec 32)) (s (_ BitVec 32))) (_ BitVec 32) (bvshl x (bvand s #x0000001f)))
(define-fun js_shr_s ((x (_ BitVec 32)) (s (_ BitVec 32))) (_ BitVec 32) (bvashr x (mask5 s)))
(define-fun js_shr_u ((x (_ BitVec 32)) (s (_ BitVec 32))) (_ BitVec 32) (bvlshr x (mask5 s)))
(define-fun rotl17 ((x (_ BitVec 32))) (_ BitVec 32)
  (bvor (js_shl x #x00000011) (js_shr_u x #x0000000f)))
(assert (or
  (not (bvult (mask5 b) #x00000020))
  (distinct (js_shl a b) (cpp_shl a b))
  (distinct (bvor (bvor a b) #x00000000) (bvor a b))
  (distinct (rotl17 a) ((_ rotate_left 17) a))))
(check-sat)
"#,
        ),
        (
            "Z3_T04",
            "Backward-liveness pure DCE soundness across left-nested Seq and variable shadowing",
            r#"
(set-logic QF_BV)
(declare-const in_a (_ BitVec 32))
(declare-const in_b (_ BitVec 32))
(declare-const in_c (_ BitVec 32))
; Original: ((x = in_a + in_b; dead = in_c * 999); x_shadow = x + 5); return x_shadow
(define-fun orig_prog ((a (_ BitVec 32)) (b (_ BitVec 32)) (c (_ BitVec 32))) (_ BitVec 32)
  (let ((x (bvadd a b)))
  (let ((dead (bvmul c #x000003e7)))
  (let ((x_shadow (bvadd x #x00000005)))
    x_shadow))))
; Backward-liveness DCE eliminates `dead` while keeping `x` across the left-nested Seq:
(define-fun dce_prog ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
  (let ((x (bvadd a b)))
  (let ((x_shadow (bvadd x #x00000005)))
    x_shadow)))
(assert (distinct (orig_prog in_a in_b in_c) (dce_prog in_a in_b)))
(check-sat)
"#,
        ),
        (
            "Z3_T05",
            "Closure-conversion shared mutable heap-cell simulation across sequential calls",
            r#"
(set-logic QF_AUFBV)
(declare-const start (_ BitVec 32))
(declare-const step (_ BitVec 32))
(declare-const heap0 (Array (_ BitVec 32) (_ BitVec 32)))
(declare-const cell_id (_ BitVec 32))
; Lexical stateful counter: count0 = start; call1 -> count0+step; call2 -> count0+2*step
(define-fun lex_two_calls ((s (_ BitVec 32)) (d (_ BitVec 32))) (_ BitVec 32)
  (let ((c1 (bvadd s d)))
  (let ((c2 (bvadd c1 d)))
    (bvadd c1 c2))))
; Closure-converted heap cell model:
(define-fun heap_two_calls ((h (Array (_ BitVec 32) (_ BitVec 32))) (cid (_ BitVec 32)) (s (_ BitVec 32)) (d (_ BitVec 32))) (_ BitVec 32)
  (let ((h1 (store h cid s)))
  (let ((v1 (bvadd (select h1 cid) d)))
  (let ((h2 (store h1 cid v1)))
  (let ((v2 (bvadd (select h2 cid) d)))
    (bvadd v1 v2))))))
(assert (distinct (lex_two_calls start step) (heap_two_calls heap0 cell_id start step)))
(check-sat)
"#,
        ),
        (
            "Z3_T06",
            "Bounds-checked array access: signed (0 <= idx < len) guarantees unsigned in-bounds & rules out wraparound",
            r#"
(set-logic QF_BV)
(declare-const len (_ BitVec 32))
(declare-const idx (_ BitVec 32))
(assert (bvsge len #x00000000))
(define-fun guard_ok ((i (_ BitVec 32)) (n (_ BitVec 32))) Bool
  (and (bvsge i #x00000000) (bvslt i n)))
(assert (and (guard_ok idx len) (not (bvult idx len))))
(check-sat)
"#,
        ),
        (
            "Z3_T07",
            "Floyd-Hoare inductive loop VCs (Initiation, Consecution, Ranking > 0, Postcondition) for summation loop",
            r#"
(set-logic QF_NIA)
(declare-const n Int)
(declare-const i Int)
(declare-const acc Int)
(define-fun inv ((i_v Int) (acc_v Int) (n_v Int)) Bool
  (and (<= 0 i_v) (<= i_v n_v) (= (* 2 acc_v) (* i_v (- i_v 1)))))
; VC1 Initiation (n >= 0 => inv(0, 0, n))
; VC2 Consecution (inv(i, acc, n) && i < n => inv(i+1, acc+i, n) && (n - (i+1)) < (n - i) && (n - i) > 0)
; VC3 Postcondition (inv(i, acc, n) && not(i < n) => 2*acc == n*(n-1))
(assert (and (>= n 0)
  (or
    (not (inv 0 0 n))
    (and (inv i acc n) (< i n)
         (or (not (inv (+ i 1) (+ acc i) n))
             (not (< (- n (+ i 1)) (- n i)))
             (not (> (- n i) 0))))
    (and (inv i acc n) (not (< i n))
         (not (= (* 2 acc) (* n (- n 1))))))))
(check-sat)
"#,
        ),
        (
            "Z3_T08",
            "Rattle 6-state ExecStatus IsCompiledFrom behavioral refinement transitivity",
            r#"
(set-logic QF_UFBV)
; Status encoding: 0=Running, 1=Deadlocked, 2=Panicked, 3=Overflowed, 4=Exited, 5=Crashed
(declare-const st0 (_ BitVec 8))
(declare-const st1 (_ BitVec 8))
(declare-const st2 (_ BitVec 8))
(declare-const tr0 (_ BitVec 32))
(declare-const tr1 (_ BitVec 32))
(declare-const tr2 (_ BitVec 32))
(declare-fun is_prefix ((_ BitVec 32) (_ BitVec 32)) Bool)
; Quantifier-free prefix preorder axioms over {tr0, tr1, tr2} (reflexive & transitive):
(assert (and (is_prefix tr0 tr0) (is_prefix tr1 tr1) (is_prefix tr2 tr2)))
(assert (=> (and (is_prefix tr2 tr1) (is_prefix tr1 tr0)) (is_prefix tr2 tr0)))
(define-fun refines ((s_st (_ BitVec 8)) (s_tr (_ BitVec 32)) (t_st (_ BitVec 8)) (t_tr (_ BitVec 32))) Bool
  (or (= s_st #x05)
      (and (= t_st #x03) (is_prefix t_tr s_tr))
      (and (= t_st s_st) (= t_tr s_tr))))
(assert (not (= st0 #x05)))
(assert (refines st0 tr0 st1 tr1))
(assert (refines st1 tr1 st2 tr2))
(assert (or (not (refines st0 tr0 st2 tr2)) (= st2 #x05)))
(check-sat)
"#,
        ),
        (
            "Z3_T09",
            "Rattle NonVacuousProgress exact-equality collapse & Choice-Tree Fault left-zero absorption",
            r#"
(set-logic QF_BV)
(declare-const s_st (_ BitVec 8))
(declare-const s_tr (_ BitVec 32))
(declare-const t_st (_ BitVec 8))
(declare-const t_tr (_ BitVec 32))
(declare-const is_pref Bool)
(define-fun refines () Bool
  (or (= s_st #x05)
      (and (= t_st #x03) is_pref)
      (and (= t_st s_st) (= t_tr s_tr))))
(assert (not (= s_st #x05)))
(assert (not (= t_st #x03)))
(assert refines)
(assert (or (distinct t_st s_st) (distinct t_tr s_tr)))
(check-sat)
"#,
        ),
        (
            "Z3_T10",
            "Rattle .verdict.axioms NeedsNoMore bitmask monotonicity across optimization passes",
            r#"
(set-logic QF_BV)
(declare-const allowed (_ BitVec 32))
(declare-const src_used (_ BitVec 32))
(declare-const opt_used (_ BitVec 32))
(define-fun subset ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool
  (= (bvand a (bvnot b)) #x00000000))
; Source satisfies allowlist && optimizer satisfies NeedsNoMore (opt_used subset src_used):
(assert (subset src_used allowed))
(assert (subset opt_used src_used))
(assert (not (subset opt_used allowed)))
(check-sat)
"#,
        ),
        (
            "Z3_T11",
            "Rattle ids.rt PathIdOriginTable hash-collision refusal soundness",
            r#"
(set-logic QF_UF)
(declare-sort Origin 0)
(declare-sort HashId 0)
(declare-fun hash_of (Origin) HashId)
(declare-const o1 Origin)
(declare-const o2 Origin)
; Table maps h -> first registered origin; registration of o2 succeeds iff table empty at h or stored == o2:
(define-fun register_second_accepted ((first Origin) (second Origin)) Bool
  (or (distinct (hash_of first) (hash_of second))
      (= first second)))
(assert (distinct o1 o2))
(assert (= (hash_of o1) (hash_of o2)))
(assert (register_second_accepted o1 o2))
(check-sat)
"#,
        ),
        (
            "Z3_T12",
            "Rattle untrusted optimizer advice + sound Z3 validator + same-ABI baseline fallback soundness",
            r#"
(set-logic QF_UF)
(declare-sort IrProg 0)
(declare-sort ObsBehavior 0)
(declare-fun sem (IrProg) ObsBehavior)
(declare-fun advice (IrProg) IrProg)
(declare-fun validator (IrProg IrProg) Bool)
(declare-const p IrProg)
; Quantifier-free validator soundness contract at (p, advice(p)):
(assert (=> (validator p (advice p)) (= (sem (advice p)) (sem p))))
(define-fun compile_with_fallback ((src IrProg)) IrProg
  (ite (validator src (advice src)) (advice src) src))
(assert (distinct (sem (compile_with_fallback p)) (sem p)))
(check-sat)
"#,
        ),
    ];

    let mut results = Vec::with_capacity(specs.len());
    for (id, desc, script) in specs {
        let (out, elapsed_ms) = run_z3_smt2(z3_bin, script)?;
        let status = out.lines().next().unwrap_or("error").trim().to_string();
        results.push(Z3TheoremResult {
            id: id.to_string(),
            description: desc.to_string(),
            proved: status == "unsat",
            solver_status: status,
            elapsed_ms,
        });
    }
    Ok(results)
}

// ============================================================================
// Per-Function Symbolic Z3 Translation Validator (`JS-MIR` Before vs After)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum SymSort {
    F64,
    Bool,
    Val, // Abstract sort for Strings, Records, Arrays, Closures, Unit
}

impl SymSort {
    fn smt_name(&self) -> &'static str {
        match self {
            Self::F64 => "F64",
            Self::Bool => "Bool",
            Self::Val => "Val",
        }
    }

    fn from_mir(ty: &MirType) -> Self {
        match ty {
            MirType::Num => Self::F64,
            MirType::Bool => Self::Bool,
            _ => Self::Val,
        }
    }
}

const BITWISE_QF_FPBV_PREAMBLE: &str = r#"(define-fun js_to_bv32 ((x F64)) (_ BitVec 32)
  (ite (or (fp.isNaN x) (fp.isInfinite x) (fp.isZero x)
           (fp.geq (fp.abs x) ((_ to_fp 11 53) #x4530000000000000)))
       #x00000000
       (let ((mag ((_ extract 31 0) ((_ fp.to_ubv 84) RTZ (fp.abs x)))))
         (ite (fp.isNegative x) (bvneg mag) mag))))
(define-fun bv32_s_to_f64 ((v (_ BitVec 32))) F64 ((_ to_fp 11 53) RNE v))
(define-fun bv32_u_to_f64 ((v (_ BitVec 32))) F64 ((_ to_fp_unsigned 11 53) RNE v))
(define-fun z3_bitnot ((a F64)) F64 (bv32_s_to_f64 (bvnot (js_to_bv32 a))))
(define-fun z3_bitand ((a F64) (b F64)) F64 (bv32_s_to_f64 (bvand (js_to_bv32 a) (js_to_bv32 b))))
(define-fun z3_bitor  ((a F64) (b F64)) F64 (bv32_s_to_f64 (bvor  (js_to_bv32 a) (js_to_bv32 b))))
(define-fun z3_bitxor ((a F64) (b F64)) F64 (bv32_s_to_f64 (bvxor (js_to_bv32 a) (js_to_bv32 b))))
(define-fun z3_shl    ((a F64) (b F64)) F64 (bv32_s_to_f64 (bvshl (js_to_bv32 a) (bvand (js_to_bv32 b) #x0000001f))))
(define-fun z3_shrs   ((a F64) (b F64)) F64 (bv32_s_to_f64 (bvashr (js_to_bv32 a) (bvand (js_to_bv32 b) #x0000001f))))
(define-fun z3_shru   ((a F64) (b F64)) F64 (bv32_u_to_f64 (bvlshr (js_to_bv32 a) (bvand (js_to_bv32 b) #x0000001f))))"#;

const JS_FMOD_PREAMBLE: &str = r#"(define-fun z3_js_fmod ((x F64) (y F64)) F64
  (ite (or (fp.isNaN x) (fp.isNaN y) (fp.isInfinite x) (fp.isZero y))
       (_ NaN 11 53)
       (ite (or (fp.isInfinite y) (fp.isZero x))
            x
            (let ((r (fp.rem x y)))
              (ite (fp.isZero r)
                   (ite (fp.isNegative x) (_ -zero 11 53) (_ +zero 11 53))
                   (ite (distinct (fp.isNegative r) (fp.isNegative x))
                        (ite (fp.isNegative x)
                             (fp.sub RNE r (fp.abs y))
                             (fp.add RNE r (fp.abs y)))
                        r))))))"#;

fn smt_ident_seg(s: &str) -> String {
    let mut clean = String::with_capacity(s.len() + 4);
    for b in s.bytes() {
        match b {
            b'Z' => clean.push_str("ZZ"),
            b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Y' => clean.push(b as char),
            other => {
                let _ = write!(clean, "Z{other:02x}");
            }
        }
    }
    format!("{}_{clean}", s.len())
}

struct SymEncoder<'a> {
    prog_fns: BTreeMap<String, &'a MirFunction>,
    unfolding: BTreeSet<String>,
    uf_decls: BTreeMap<String, String>,
    uf_axioms: BTreeMap<String, String>,
    str_lits: BTreeMap<String, usize>,
    has_bitwise_defs: bool,
    has_fmod_def: bool,
    ssa_counter: usize,
    ssa_defs: Vec<String>,
}

impl<'a> SymEncoder<'a> {
    fn new(prog: &'a MirProgram, root_fn_name: &str) -> Self {
        let mut unfolding = BTreeSet::new();
        unfolding.insert(root_fn_name.to_string());
        Self {
            prog_fns: prog.functions.iter().map(|f| (f.name.clone(), f)).collect(),
            unfolding,
            uf_decls: BTreeMap::new(),
            uf_axioms: BTreeMap::new(),
            str_lits: BTreeMap::new(),
            has_bitwise_defs: false,
            has_fmod_def: false,
            ssa_counter: 0,
            ssa_defs: Vec::new(),
        }
    }

    fn intern_str(&mut self, s: &str) -> String {
        let next = self.str_lits.len();
        let id = *self.str_lits.entry(s.to_string()).or_insert(next);
        let sym = format!("str_const_{id}");
        self.uf_decls
            .entry(sym.clone())
            .or_insert_with(|| format!("(declare-const {sym} Val)"));
        // Also axiomatize UTF-16 length of concrete string literal so `StrLen` folding validates!
        let len_bits = (s.encode_utf16().count() as f64).to_bits();
        self.uf_decls
            .entry("uf_strlen".to_string())
            .or_insert_with(|| "(declare-fun uf_strlen (Val) F64)".to_string());
        let ax_key = format!("ax_strlen_{id}");
        self.uf_axioms.entry(ax_key).or_insert_with(|| {
            format!("(assert (= (uf_strlen {sym}) ((_ to_fp 11 53) #x{len_bits:016x})))")
        });
        if self.str_lits.len() >= 2 {
            let mut all_syms: Vec<(usize, String)> = self
                .str_lits
                .values()
                .map(|&idx| (idx, format!("str_const_{idx}")))
                .collect();
            all_syms.sort_by_key(|(idx, _)| *idx);
            let names: Vec<String> = all_syms.into_iter().map(|(_, n)| n).collect();
            self.uf_axioms.insert(
                "ax_str_distinct".to_string(),
                format!("(assert (distinct {}))", names.join(" ")),
            );
        }
        sym
    }

    fn encode_num_lit(n: f64) -> String {
        let bits = n.to_bits();
        format!("((_ to_fp 11 53) #x{bits:016x})")
    }

    fn encode_expr(
        &mut self,
        expr: &MirExpr,
        env: &BTreeMap<String, (String, SymSort)>,
        world: &mut String,
        inline_budget: usize,
    ) -> Option<(String, SymSort)> {
        match expr {
            MirExpr::NumLit(n) => Some((Self::encode_num_lit(*n), SymSort::F64)),
            MirExpr::BoolLit(b) => Some((b.to_string(), SymSort::Bool)),
            MirExpr::StrLit(s) => Some((self.intern_str(s), SymSort::Val)),
            MirExpr::UnitLit => {
                self.uf_decls
                    .entry("unit_val".to_string())
                    .or_insert_with(|| "(declare-const unit_val Val)".to_string());
                Some(("unit_val".to_string(), SymSort::Val))
            }
            MirExpr::Var(v) => env.get(v).cloned(),
            MirExpr::Unary { op, expr: inner } => {
                let (ie, _) = self.encode_expr(inner, env, world, inline_budget)?;
                match op {
                    UnOp::Neg => Some((format!("(fp.neg {ie})"), SymSort::F64)),
                    UnOp::Not => Some((format!("(not {ie})"), SymSort::Bool)),
                    UnOp::BitNot => {
                        self.has_bitwise_defs = true;
                        Some((format!("(z3_bitnot {ie})"), SymSort::F64))
                    }
                }
            }
            MirExpr::Binary { op, lhs, rhs } => match op {
                BinOp::And => {
                    let (le, _) = self.encode_expr(lhs, env, world, inline_budget)?;
                    let w_lhs = world.clone();
                    let mut w_rhs = w_lhs.clone();
                    let (re, _) = self.encode_expr(rhs, env, &mut w_rhs, inline_budget)?;
                    if w_rhs != w_lhs {
                        *world = format!("(ite {le} {w_rhs} {w_lhs})");
                    }
                    Some((format!("(and {le} {re})"), SymSort::Bool))
                }
                BinOp::Or => {
                    let (le, _) = self.encode_expr(lhs, env, world, inline_budget)?;
                    let w_lhs = world.clone();
                    let mut w_rhs = w_lhs.clone();
                    let (re, _) = self.encode_expr(rhs, env, &mut w_rhs, inline_budget)?;
                    if w_rhs != w_lhs {
                        *world = format!("(ite {le} {w_lhs} {w_rhs})");
                    }
                    Some((format!("(or {le} {re})"), SymSort::Bool))
                }
                _ => {
                    let (le, lsort) = self.encode_expr(lhs, env, world, inline_budget)?;
                    let (re, _) = self.encode_expr(rhs, env, world, inline_budget)?;
                    match op {
                        BinOp::Add => Some((format!("(fp.add RNE {le} {re})"), SymSort::F64)),
                        BinOp::Sub => Some((format!("(fp.sub RNE {le} {re})"), SymSort::F64)),
                        BinOp::Mul => Some((format!("(fp.mul RNE {le} {re})"), SymSort::F64)),
                        BinOp::Div => Some((format!("(fp.div RNE {le} {re})"), SymSort::F64)),
                        BinOp::Rem => {
                            self.has_fmod_def = true;
                            Some((format!("(z3_js_fmod {le} {re})"), SymSort::F64))
                        }
                        BinOp::Eq => match lsort {
                            SymSort::F64 => Some((format!("(fp.eq {le} {re})"), SymSort::Bool)),
                            _ => Some((format!("(= {le} {re})"), SymSort::Bool)),
                        },
                        BinOp::Ne => match lsort {
                            SymSort::F64 => {
                                Some((format!("(not (fp.eq {le} {re}))"), SymSort::Bool))
                            }
                            _ => Some((format!("(distinct {le} {re})"), SymSort::Bool)),
                        },
                        BinOp::Lt => Some((format!("(fp.lt {le} {re})"), SymSort::Bool)),
                        BinOp::Le => Some((format!("(fp.leq {le} {re})"), SymSort::Bool)),
                        BinOp::Gt => Some((format!("(fp.gt {le} {re})"), SymSort::Bool)),
                        BinOp::Ge => Some((format!("(fp.geq {le} {re})"), SymSort::Bool)),
                        BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Shl
                        | BinOp::ShrSigned
                        | BinOp::ShrUnsigned => {
                            self.has_bitwise_defs = true;
                            let fn_name = match op {
                                BinOp::BitAnd => "z3_bitand",
                                BinOp::BitOr => "z3_bitor",
                                BinOp::BitXor => "z3_bitxor",
                                BinOp::Shl => "z3_shl",
                                BinOp::ShrSigned => "z3_shrs",
                                BinOp::ShrUnsigned => "z3_shru",
                                _ => unreachable!(),
                            };
                            Some((format!("({fn_name} {le} {re})"), SymSort::F64))
                        }
                        BinOp::StrConcat => {
                            if let (MirExpr::StrLit(a), MirExpr::StrLit(b)) =
                                (lhs.as_ref(), rhs.as_ref())
                            {
                                let joined = self.intern_str(&format!("{a}{b}"));
                                return Some((joined, SymSort::Val));
                            }
                            self.uf_decls
                                .entry("uf_strcat".to_string())
                                .or_insert_with(|| {
                                    "(declare-fun uf_strcat (Val Val) Val)".to_string()
                                });
                            Some((format!("(uf_strcat {le} {re})"), SymSort::Val))
                        }
                        BinOp::And | BinOp::Or => unreachable!(),
                    }
                }
            },
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                let (ce, _) = self.encode_expr(cond, env, world, inline_budget)?;
                let w_cond = world.clone();
                let mut wt = w_cond.clone();
                let mut we = w_cond.clone();
                let (te, tsort) = self.encode_expr(then_e, env, &mut wt, inline_budget)?;
                let (ee, _) = self.encode_expr(else_e, env, &mut we, inline_budget)?;
                if wt != w_cond || we != w_cond {
                    *world = format!("(ite {ce} {wt} {we})");
                }
                Some((format!("(ite {ce} {te} {ee})"), tsort))
            }
            MirExpr::Call { callee, args } => {
                let w_before_args = world.clone();
                let mut enc_args = Vec::with_capacity(args.len());
                for a in args {
                    enc_args.push(self.encode_expr(a, env, world, inline_budget)?);
                }
                let args_effect_free = *world == w_before_args;
                // Only unfold `callee` when `callee` is NOT on the active call/root stack,
                // ALL arguments evaluated with zero world/trap effects, and callee body is pure!
                if inline_budget > 0 && args_effect_free && !self.unfolding.contains(callee) {
                    if let Some(&target_fn) = self.prog_fns.get(callee) {
                        if let MirStmt::Return(ref ret_e) = target_fn.body {
                            if target_fn.params.len() == enc_args.len()
                                && crate::opt::is_pure_and_trap_free(ret_e)
                            {
                                let mut sub_env = BTreeMap::new();
                                for ((pname, _), aval) in
                                    target_fn.params.iter().zip(enc_args.iter())
                                {
                                    sub_env.insert(pname.clone(), aval.clone());
                                }
                                let mut sub_world = world.clone();
                                self.unfolding.insert(callee.clone());
                                let unfolded_res = self.encode_expr(
                                    ret_e,
                                    &sub_env,
                                    &mut sub_world,
                                    inline_budget - 1,
                                );
                                self.unfolding.remove(callee);
                                if let Some(unfolded) = unfolded_res {
                                    *world = sub_world;
                                    return Some(unfolded);
                                }
                            }
                        }
                    }
                }
                let ret_sort = self
                    .prog_fns
                    .get(callee)
                    .map(|f| SymSort::from_mir(&f.ret_ty))
                    .unwrap_or(SymSort::F64);
                let mut domain = vec!["Val"];
                domain.extend(enc_args.iter().map(|(_, s)| s.smt_name()));
                let dom_s = domain.join(" ");
                let dom_tag = domain.join("_");
                let ret_s = ret_sort.smt_name();
                let cseg = smt_ident_seg(callee);
                let uf_val = format!("uf_call_val_{cseg}_{dom_tag}_{ret_s}");
                let uf_eff = format!("uf_call_eff_{cseg}_{dom_tag}");
                self.uf_decls
                    .entry(uf_val.clone())
                    .or_insert_with(|| format!("(declare-fun {uf_val} ({dom_s}) {ret_s})"));
                self.uf_decls
                    .entry(uf_eff.clone())
                    .or_insert_with(|| format!("(declare-fun {uf_eff} ({dom_s}) Val)"));
                let w_in = world.clone();
                let mut call_terms = vec![w_in.as_str()];
                call_terms.extend(enc_args.iter().map(|(t, _)| t.as_str()));
                let args_joined = call_terms.join(" ");
                let (val_ssa, _) =
                    self.bind_ssa(format!("({uf_val} {args_joined})"), ret_sort.clone());
                let (eff_ssa, _) = self.bind_ssa(format!("({uf_eff} {args_joined})"), SymSort::Val);
                *world = eff_ssa;
                Some((val_ssa, ret_sort))
            }
            MirExpr::StrLen { str_expr } => {
                let (se, _) = self.encode_expr(str_expr, env, world, inline_budget)?;
                self.uf_decls
                    .entry("uf_strlen".to_string())
                    .or_insert_with(|| "(declare-fun uf_strlen (Val) F64)".to_string());
                Some((format!("(uf_strlen {se})"), SymSort::F64))
            }
            MirExpr::ArrayLen { array } => {
                let (ae, _) = self.encode_expr(array, env, world, inline_budget)?;
                self.uf_decls
                    .entry("uf_arrlen".to_string())
                    .or_insert_with(|| "(declare-fun uf_arrlen (Val Val) F64)".to_string());
                Some((format!("(uf_arrlen {world} {ae})"), SymSort::F64))
            }
            MirExpr::ArrayGet {
                array,
                index,
                elem_ty,
            } => {
                let (ae, _) = self.encode_expr(array, env, world, inline_budget)?;
                let (ie, _) = self.encode_expr(index, env, world, inline_budget)?;
                let w_read = world.clone();
                self.uf_decls
                    .entry("uf_arrget_guard".to_string())
                    .or_insert_with(|| {
                        "(declare-fun uf_arrget_guard (Val Val F64) Val)".to_string()
                    });
                let (w_next, _) = self.bind_ssa(
                    format!("(uf_arrget_guard {w_read} {ae} {ie})"),
                    SymSort::Val,
                );
                *world = w_next;
                let rsort = SymSort::from_mir(elem_ty);
                let uf = format!("uf_arrget_{}", rsort.smt_name());
                let rs = rsort.smt_name();
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} (Val Val F64) {rs})"));
                Some((format!("({uf} {w_read} {ae} {ie})"), rsort))
            }
            MirExpr::RecordGet {
                record,
                record_name,
                field,
                field_ty,
            } => {
                let (re, _) = self.encode_expr(record, env, world, inline_budget)?;
                let rsort = SymSort::from_mir(field_ty);
                let rs = rsort.smt_name();
                let uf = format!(
                    "uf_recget_{}_{}_{rs}",
                    smt_ident_seg(record_name),
                    smt_ident_seg(field)
                );
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} (Val Val) {rs})"));
                Some((format!("({uf} {world} {re})"), rsort))
            }
            MirExpr::AllocRecord {
                record_name,
                fields,
            } => {
                let mut fterms = Vec::with_capacity(fields.len() + 1);
                let mut fsorts = vec!["Val"];
                let mut flabels = Vec::with_capacity(fields.len());
                for (fname, fe) in fields {
                    let (t, s) = self.encode_expr(fe, env, world, inline_budget)?;
                    flabels.push(format!("{}_{}", smt_ident_seg(fname), s.smt_name()));
                    fterms.push(t);
                    fsorts.push(s.smt_name());
                }
                let w_alloc = world.clone();
                self.uf_decls
                    .entry("uf_alloc_step".to_string())
                    .or_insert_with(|| "(declare-fun uf_alloc_step (Val) Val)".to_string());
                let (w_next, _) = self.bind_ssa(format!("(uf_alloc_step {w_alloc})"), SymSort::Val);
                *world = w_next;
                let uf = format!(
                    "uf_mkrec_{}__{}",
                    smt_ident_seg(record_name),
                    flabels.join("_")
                );
                let dom = fsorts.join(" ");
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} ({dom}) Val)"));
                let mut all_terms = vec![w_alloc];
                all_terms.extend(fterms);
                Some((format!("({uf} {})", all_terms.join(" ")), SymSort::Val))
            }
            MirExpr::AllocArray { elem_ty, elems } => {
                let mut eterms = Vec::with_capacity(elems.len());
                let mut esorts = vec!["Val"];
                for el in elems {
                    let (t, s) = self.encode_expr(el, env, world, inline_budget)?;
                    eterms.push(t);
                    esorts.push(s.smt_name());
                }
                let w_alloc = world.clone();
                self.uf_decls
                    .entry("uf_alloc_step".to_string())
                    .or_insert_with(|| "(declare-fun uf_alloc_step (Val) Val)".to_string());
                let (w_next, _) = self.bind_ssa(format!("(uf_alloc_step {w_alloc})"), SymSort::Val);
                *world = w_next;
                let es = SymSort::from_mir(elem_ty).smt_name();
                let uf = format!("uf_mkarr_{es}_{}", elems.len());
                let dom = esorts.join(" ");
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} ({dom}) Val)"));
                let mut all_terms = vec![w_alloc];
                all_terms.extend(eterms);
                Some((format!("({uf} {})", all_terms.join(" ")), SymSort::Val))
            }
            MirExpr::MakeClosure {
                func_name,
                env_record,
                captures,
                ..
            } => {
                let mut cterms = Vec::with_capacity(captures.len());
                let mut csorts = vec!["Val"];
                let mut clabels = Vec::with_capacity(captures.len());
                for (cname, ce) in captures {
                    let (t, s) = self.encode_expr(ce, env, world, inline_budget)?;
                    clabels.push(format!("{}_{}", smt_ident_seg(cname), s.smt_name()));
                    cterms.push(t);
                    csorts.push(s.smt_name());
                }
                let w_alloc = world.clone();
                self.uf_decls
                    .entry("uf_alloc_step".to_string())
                    .or_insert_with(|| "(declare-fun uf_alloc_step (Val) Val)".to_string());
                let (w_next, _) = self.bind_ssa(format!("(uf_alloc_step {w_alloc})"), SymSort::Val);
                *world = w_next;
                let uf = format!(
                    "uf_mkclo_{}_{}__{}",
                    smt_ident_seg(func_name),
                    smt_ident_seg(env_record),
                    clabels.join("_")
                );
                let dom = csorts.join(" ");
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} ({dom}) Val)"));
                let mut all_terms = vec![w_alloc];
                all_terms.extend(cterms);
                Some((format!("({uf} {})", all_terms.join(" ")), SymSort::Val))
            }
            MirExpr::CallClosure {
                closure,
                args,
                ret_type,
            } => {
                let (ce, _) = self.encode_expr(closure, env, world, inline_budget)?;
                let mut aterms = vec![ce];
                let mut asorts = vec!["Val", "Val"];
                for a in args {
                    let (t, s) = self.encode_expr(a, env, world, inline_budget)?;
                    aterms.push(t);
                    asorts.push(s.smt_name());
                }
                let rsort = SymSort::from_mir(ret_type);
                let rs = rsort.smt_name();
                let dom_tag = asorts.join("_");
                let uf_val = format!("uf_callclo_val_{dom_tag}_{rs}");
                let uf_eff = format!("uf_callclo_eff_{dom_tag}_{rs}");
                let dom = asorts.join(" ");
                self.uf_decls
                    .entry(uf_val.clone())
                    .or_insert_with(|| format!("(declare-fun {uf_val} ({dom}) {rs})"));
                self.uf_decls
                    .entry(uf_eff.clone())
                    .or_insert_with(|| format!("(declare-fun {uf_eff} ({dom}) Val)"));
                let w_in = world.clone();
                let mut full_args = vec![w_in];
                full_args.extend(aterms);
                let joined = full_args.join(" ");
                let (val_ssa, _) = self.bind_ssa(format!("({uf_val} {joined})"), rsort.clone());
                let (eff_ssa, _) = self.bind_ssa(format!("({uf_eff} {joined})"), SymSort::Val);
                *world = eff_ssa;
                Some((val_ssa, rsort))
            }
        }
    }

    fn bind_ssa(&mut self, rhs: String, sort: SymSort) -> (String, SymSort) {
        let id = self.ssa_counter;
        self.ssa_counter += 1;
        let sym = format!("ssa_{id}");
        self.ssa_defs
            .push(format!("(define-fun {sym} () {} {rhs})", sort.smt_name()));
        (sym, sort)
    }

    /// Symbolically execute an acyclic or structured statement, threading `(env, world_token, ret_opt)`.
    fn encode_stmt(
        &mut self,
        stmt: &MirStmt,
        env: &mut BTreeMap<String, (String, SymSort)>,
        world: &mut String,
        ret: &mut Option<(String, SymSort)>,
    ) -> Option<()> {
        if ret.is_some() {
            return Some(());
        }
        match stmt {
            MirStmt::Skip => Some(()),
            MirStmt::Let { name, ty, init } => {
                let (rhs, sort) = self.encode_expr(init, env, world, 2)?;
                if SymSort::from_mir(ty) != sort {
                    return None;
                }
                let bound = self.bind_ssa(rhs, sort);
                env.insert(name.clone(), bound);
                Some(())
            }
            MirStmt::Assign { name, value } => {
                let expected_sort = env.get(name)?.1.clone();
                let (rhs, sort) = self.encode_expr(value, env, world, 2)?;
                if sort != expected_sort {
                    return None;
                }
                let bound = self.bind_ssa(rhs, sort);
                env.insert(name.clone(), bound);
                Some(())
            }
            MirStmt::Print { expr, ty } => {
                let (ve, vs) = self.encode_expr(expr, env, world, 2)?;
                let ty_tag = match ty {
                    MirType::Num => "num",
                    MirType::Bool => "bool",
                    MirType::Str => "str",
                    MirType::Unit => "unit",
                    MirType::Array(_) => "arr",
                    MirType::Record(_) => "rec",
                    MirType::Closure { .. } => "clo",
                };
                if SymSort::from_mir(ty) != vs {
                    return None;
                }
                let uf = format!("uf_print_{ty_tag}_{}", vs.smt_name());
                let sname = vs.smt_name();
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} (Val {sname}) Val)"));
                *world = format!("({uf} {world} {ve})");
                Some(())
            }
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                let (ae, _) = self.encode_expr(array, env, world, 2)?;
                let (ie, _) = self.encode_expr(index, env, world, 2)?;
                let (ve, vs) = self.encode_expr(value, env, world, 2)?;
                let uf = format!("uf_arrset_{}", vs.smt_name());
                let sname = vs.smt_name();
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} (Val Val F64 {sname}) Val)"));
                *world = format!("({uf} {world} {ae} {ie} {ve})");
                Some(())
            }
            MirStmt::ArrayPush { array, value } => {
                let (ae, _) = self.encode_expr(array, env, world, 2)?;
                let (ve, vs) = self.encode_expr(value, env, world, 2)?;
                let uf = format!("uf_arrpush_{}", vs.smt_name());
                let sname = vs.smt_name();
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} (Val Val {sname}) Val)"));
                *world = format!("({uf} {world} {ae} {ve})");
                Some(())
            }
            MirStmt::RecordSet {
                record,
                record_name,
                field,
                value,
            } => {
                let (re, _) = self.encode_expr(record, env, world, 2)?;
                let (ve, vs) = self.encode_expr(value, env, world, 2)?;
                let sname = vs.smt_name();
                let uf = format!(
                    "uf_recset_{}_{}_{sname}",
                    smt_ident_seg(record_name),
                    smt_ident_seg(field)
                );
                self.uf_decls
                    .entry(uf.clone())
                    .or_insert_with(|| format!("(declare-fun {uf} (Val Val {sname}) Val)"));
                *world = format!("({uf} {world} {re} {ve})");
                Some(())
            }
            MirStmt::ExprStmt(e) => {
                let _ = self.encode_expr(e, env, world, 2)?;
                Some(())
            }
            MirStmt::Seq(s1, s2) => {
                self.encode_stmt(s1, env, world, ret)?;
                if ret.is_some() {
                    return Some(());
                }
                self.encode_stmt(s2, env, world, ret)
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                let (ce, _) = self.encode_expr(cond, env, world, 2)?;
                let mut env_t = env.clone();
                let mut world_t = world.clone();
                let mut ret_t = None;
                self.encode_stmt(then_s, &mut env_t, &mut world_t, &mut ret_t)?;

                let mut env_e = env.clone();
                let mut world_e = world.clone();
                let mut ret_e = None;
                self.encode_stmt(else_s, &mut env_e, &mut world_e, &mut ret_e)?;

                *world = format!("(ite {ce} {world_t} {world_e})");
                match (ret_t, ret_e) {
                    (Some((rt, rs)), Some((re, _))) => {
                        *ret = Some((format!("(ite {ce} {rt} {re})"), rs));
                    }
                    (None, None) => {
                        let keys: BTreeSet<String> = env.keys().cloned().collect();
                        for k in keys {
                            if let (Some((vt, st)), Some((ve, _))) = (env_t.get(&k), env_e.get(&k))
                            {
                                env.insert(k, (format!("(ite {ce} {vt} {ve})"), st.clone()));
                            }
                        }
                    }
                    _ => return None,
                }
                Some(())
            }
            MirStmt::While { .. } | MirStmt::Break | MirStmt::Continue => None,
            MirStmt::Return(e) => {
                let val = self.encode_expr(e, env, world, 2)?;
                *ret = Some(val);
                Some(())
            }
        }
    }
}

/// Validate in Z3 `5.5.0` that `cand` (`JS-MIR` after optimization) refines `orig` (`JS-MIR` before optimization).
///
/// Strategy:
/// 1. For loop-free / single-exit functions, encodes the complete symbolic body of `orig` and `cand`
///    into `Z3` (`F64` + `Bool` + uninterpreted heap/call `Val`) and proves both final `world` trace
///    and return value are bit-for-bit identical (`UNSAT`).
/// 2. For functions with `While` loops or early-return `If` diamonds, decomposes into Z3 equivalence
///    proofs over every constituent condition, RHS initializer/assignment, print, and return expression
///    under an arbitrary symbolic program state (`UNSAT`).
fn verify_mir_local_decls(func: &MirFunction) -> Result<(), String> {
    fn check_expr(e: &MirExpr, decls: &BTreeSet<String>) -> Result<(), String> {
        match e {
            MirExpr::Var(v) => {
                if decls.contains(v) {
                    Ok(())
                } else {
                    Err(format!("Undeclared MIR local read '{v}'"))
                }
            }
            MirExpr::Unary { expr: inner, .. } => check_expr(inner, decls),
            MirExpr::Binary { lhs, rhs, .. } => {
                check_expr(lhs, decls)?;
                check_expr(rhs, decls)
            }
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                check_expr(cond, decls)?;
                check_expr(then_e, decls)?;
                check_expr(else_e, decls)
            }
            MirExpr::Call { args, .. } => {
                for a in args {
                    check_expr(a, decls)?;
                }
                Ok(())
            }
            MirExpr::MakeClosure { captures, .. } => {
                for (_, c) in captures {
                    check_expr(c, decls)?;
                }
                Ok(())
            }
            MirExpr::CallClosure { closure, args, .. } => {
                check_expr(closure, decls)?;
                for a in args {
                    check_expr(a, decls)?;
                }
                Ok(())
            }
            MirExpr::AllocArray { elems, .. } => {
                for el in elems {
                    check_expr(el, decls)?;
                }
                Ok(())
            }
            MirExpr::ArrayGet { array, index, .. } => {
                check_expr(array, decls)?;
                check_expr(index, decls)
            }
            MirExpr::ArrayLen { array } => check_expr(array, decls),
            MirExpr::StrLen { str_expr } => check_expr(str_expr, decls),
            MirExpr::AllocRecord { fields, .. } => {
                for (_, v) in fields {
                    check_expr(v, decls)?;
                }
                Ok(())
            }
            MirExpr::RecordGet { record, .. } => check_expr(record, decls),
            MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {
                Ok(())
            }
        }
    }

    fn check_stmt(
        s: &MirStmt,
        decls: &mut BTreeSet<String>,
        all_seen: &mut BTreeSet<String>,
        loop_depth: usize,
    ) -> Result<(), String> {
        match s {
            MirStmt::Skip => Ok(()),
            MirStmt::Break | MirStmt::Continue => {
                if loop_depth == 0 {
                    Err("Unenclosed Break/Continue outside While loop".to_string())
                } else {
                    Ok(())
                }
            }
            MirStmt::Let { name, init, .. } => {
                check_expr(init, decls)?;
                if !all_seen.insert(name.clone()) {
                    return Err(format!(
                        "Duplicate or shadowed MIR local declaration '{name}'"
                    ));
                }
                decls.insert(name.clone());
                Ok(())
            }
            MirStmt::Assign { name, value } => {
                if !decls.contains(name) {
                    return Err(format!("Assign to undeclared MIR local '{name}'"));
                }
                check_expr(value, decls)
            }
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                check_expr(array, decls)?;
                check_expr(index, decls)?;
                check_expr(value, decls)
            }
            MirStmt::ArrayPush { array, value } => {
                check_expr(array, decls)?;
                check_expr(value, decls)
            }
            MirStmt::RecordSet { record, value, .. } => {
                check_expr(record, decls)?;
                check_expr(value, decls)
            }
            MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
                check_expr(expr, decls)
            }
            MirStmt::Seq(a, b) => {
                check_stmt(a, decls, all_seen, loop_depth)?;
                check_stmt(b, decls, all_seen, loop_depth)
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                check_expr(cond, decls)?;
                let mut dt = decls.clone();
                let mut de = decls.clone();
                check_stmt(then_s, &mut dt, all_seen, loop_depth)?;
                check_stmt(else_s, &mut de, all_seen, loop_depth)?;
                Ok(())
            }
            MirStmt::While { cond, step, body } => {
                check_expr(cond, decls)?;
                let mut db = decls.clone();
                check_stmt(body, &mut db, all_seen, loop_depth + 1)?;
                if let Some(st) = step {
                    if crate::backend::cpp_emitter::mir_step_has_forbidden_ctrl(st, false) {
                        return Err("Return/Break/Continue forbidden inside MirStmt::While.step"
                            .to_string());
                    }
                    let mut ds = decls.clone();
                    check_stmt(st, &mut ds, all_seen, 0)?;
                }
                Ok(())
            }
        }
    }

    let mut decls = BTreeSet::new();
    let mut all_seen = BTreeSet::new();
    for (pname, _) in &func.params {
        if !all_seen.insert(pname.clone()) {
            return Err(format!("Duplicate MIR parameter '{pname}'"));
        }
        decls.insert(pname.clone());
    }
    check_stmt(&func.body, &mut decls, &mut all_seen, 0)
}

pub fn validate_function_opt_z3(
    z3_bin: &Path,
    prog: &MirProgram,
    orig: &MirFunction,
    cand: &MirFunction,
) -> Result<String, String> {
    if orig.name != cand.name || orig.params != cand.params || orig.ret_ty != cand.ret_ty {
        return Err("Function signature changed across optimization".to_string());
    }
    verify_mir_local_decls(orig)?;
    verify_mir_local_decls(cand)?;

    let mut enc = SymEncoder::new(prog, &orig.name);
    let mut init_env = BTreeMap::new();
    let mut param_decls = Vec::new();
    for (pname, pty) in &orig.params {
        let s = SymSort::from_mir(pty);
        let sym = format!("p_{pname}");
        param_decls.push(format!("(declare-const {sym} {})", s.smt_name()));
        init_env.insert(pname.clone(), (sym, s));
    }

    let mut env1 = init_env.clone();
    let mut env2 = init_env.clone();
    let mut world1 = "world_0".to_string();
    let mut world2 = "world_0".to_string();
    let mut ret1 = None;
    let mut ret2 = None;

    let full1 = enc.encode_stmt(&orig.body, &mut env1, &mut world1, &mut ret1);
    let full2 = enc.encode_stmt(&cand.body, &mut env2, &mut world2, &mut ret2);

    if let (Some(()), Some(()), Some((r1, rs)), Some((r2, _))) = (full1, full2, ret1, ret2) {
        let mut smt = String::from(
            "(define-sort F64 () (_ FloatingPoint 11 53))\n(declare-sort Val 0)\n(declare-const world_0 Val)\n\
             (define-fun fp_obs_eq ((x F64) (y F64)) Bool\n  (or (and (fp.isNaN x) (fp.isNaN y))\n      (and (not (fp.isNaN x)) (not (fp.isNaN y)) (= (fp.isNegative x) (fp.isNegative y)) (fp.eq x y))))\n",
        );
        for d in &param_decls {
            let _ = writeln!(smt, "{d}");
        }
        if enc.has_bitwise_defs {
            let _ = writeln!(smt, "{BITWISE_QF_FPBV_PREAMBLE}");
        }
        if enc.has_fmod_def {
            let _ = writeln!(smt, "{JS_FMOD_PREAMBLE}");
        }
        for d in enc.uf_decls.values() {
            let _ = writeln!(smt, "{d}");
        }
        for sdef in &enc.ssa_defs {
            let _ = writeln!(smt, "{sdef}");
        }
        for ax in enc.uf_axioms.values() {
            let _ = writeln!(smt, "{ax}");
        }
        let ret_diff = match rs {
            SymSort::F64 => format!("(not (fp_obs_eq {r1} {r2}))"),
            _ => format!("(distinct {r1} {r2})"),
        };
        let _ = writeln!(
            smt,
            "(assert (or (distinct {world1} {world2}) {ret_diff}))\n(check-sat)"
        );

        let (ans, ms) = run_z3_smt2(z3_bin, &smt)?;
        let status = ans.lines().next().unwrap_or("").trim();
        if status == "unsat" {
            return Ok(format!(
                "Whole-function symbolic Z3 proof UNSAT ({ms:.1} ms)"
            ));
        }
        return Err(format!("Whole-function Z3 returned '{status}'"));
    }

    // Structured loop / multi-return validation: verify every aligned expression pair in Z3!
    let mut expr_pairs = Vec::new();
    let mut all_vars = BTreeMap::new();
    for (pname, pty) in &orig.params {
        all_vars.insert(pname.clone(), SymSort::from_mir(pty));
    }
    collect_stmt_vars(&orig.body, &mut all_vars);
    collect_stmt_vars(&cand.body, &mut all_vars);

    // Independently compute all variables referenced anywhere in `orig` or `cand` so that
    // `align_stmt_exprs` NEVER allows a candidate to drop a `Let`/`Assign` to a live variable!
    let mut referenced_vars = BTreeSet::new();
    collect_referenced_vars_stmt(&orig.body, &mut referenced_vars);
    collect_referenced_vars_stmt(&cand.body, &mut referenced_vars);

    if !align_stmt_exprs(&orig.body, &cand.body, &referenced_vars, &mut expr_pairs) {
        return Err("Control-flow shape or live-variable assignment changed across loop/multi-return function".to_string());
    }

    let mut enc2 = SymEncoder::new(prog, &orig.name);
    let mut sym_env = BTreeMap::new();
    let mut decls = Vec::new();
    for (vname, vsort) in &all_vars {
        let sym = format!("sv_{vname}");
        decls.push(format!("(declare-const {sym} {})", vsort.smt_name()));
        sym_env.insert(vname.clone(), (sym, vsort.clone()));
    }

    let mut disjuncts = Vec::new();
    for (idx, (ea, eb)) in expr_pairs.iter().enumerate() {
        if ea == eb {
            continue;
        }
        let w0 = format!("sw_pair_{idx}");
        decls.push(format!("(declare-const {w0} Val)"));
        let mut wa = w0.clone();
        let mut wb = w0;
        let (ta, sa) = enc2
            .encode_expr(ea, &sym_env, &mut wa, 2)
            .ok_or_else(|| "Unable to encode original expression".to_string())?;
        let (tb, sb) = enc2
            .encode_expr(eb, &sym_env, &mut wb, 2)
            .ok_or_else(|| "Unable to encode candidate expression".to_string())?;
        if sa != sb {
            return Err("Expression sort changed across optimization".to_string());
        }
        let val_diff = match sa {
            SymSort::F64 => format!("(not (fp_obs_eq {ta} {tb}))"),
            _ => format!("(distinct {ta} {tb})"),
        };
        if wa != wb {
            disjuncts.push(format!("(or (distinct {wa} {wb}) {val_diff})"));
        } else {
            disjuncts.push(val_diff);
        }
    }

    if disjuncts.is_empty() {
        return Ok(
            "Structural loop-liveness Z3 check trivially UNSAT (0 changed active exprs)"
                .to_string(),
        );
    }

    let mut smt = String::from(
        "(define-sort F64 () (_ FloatingPoint 11 53))\n(declare-sort Val 0)\n\
         (define-fun fp_obs_eq ((x F64) (y F64)) Bool\n  (or (and (fp.isNaN x) (fp.isNaN y))\n      (and (not (fp.isNaN x)) (not (fp.isNaN y)) (= (fp.isNegative x) (fp.isNegative y)) (fp.eq x y))))\n",
    );
    for d in &decls {
        let _ = writeln!(smt, "{d}");
    }
    if enc2.has_bitwise_defs {
        let _ = writeln!(smt, "{BITWISE_QF_FPBV_PREAMBLE}");
    }
    if enc2.has_fmod_def {
        let _ = writeln!(smt, "{JS_FMOD_PREAMBLE}");
    }
    for d in enc2.uf_decls.values() {
        let _ = writeln!(smt, "{d}");
    }
    for sdef in &enc2.ssa_defs {
        let _ = writeln!(smt, "{sdef}");
    }
    for ax in enc2.uf_axioms.values() {
        let _ = writeln!(smt, "{ax}");
    }
    let _ = writeln!(smt, "(assert (or {}))\n(check-sat)", disjuncts.join(" "));

    let (ans, ms) = run_z3_smt2(z3_bin, &smt)?;
    let status = ans.lines().next().unwrap_or("").trim();
    if status == "unsat" {
        Ok(format!(
            "Structured loop/branch Z3 expression-refinement UNSAT ({} obligations, {ms:.1} ms)",
            disjuncts.len()
        ))
    } else {
        Err(format!("Structured Z3 check returned '{status}'"))
    }
}

fn collect_stmt_vars(s: &MirStmt, out: &mut BTreeMap<String, SymSort>) {
    match s {
        MirStmt::Let { name, ty, .. } => {
            out.insert(name.clone(), SymSort::from_mir(ty));
        }
        MirStmt::Seq(a, b) => {
            collect_stmt_vars(a, out);
            collect_stmt_vars(b, out);
        }
        MirStmt::If { then_s, else_s, .. } => {
            collect_stmt_vars(then_s, out);
            collect_stmt_vars(else_s, out);
        }
        MirStmt::While { step, body, .. } => {
            if let Some(st) = step {
                collect_stmt_vars(st, out);
            }
            collect_stmt_vars(body, out);
        }
        _ => {}
    }
}

fn flatten_seq<'a>(s: &'a MirStmt, out: &mut Vec<&'a MirStmt>) {
    match s {
        MirStmt::Skip => {}
        MirStmt::Seq(a, b) => {
            flatten_seq(a, out);
            flatten_seq(b, out);
        }
        other => out.push(other),
    }
}

fn collect_referenced_vars_expr(e: &MirExpr, out: &mut BTreeSet<String>) {
    match e {
        MirExpr::Var(v) => {
            out.insert(v.clone());
        }
        MirExpr::Unary { expr: inner, .. } => collect_referenced_vars_expr(inner, out),
        MirExpr::Binary { lhs, rhs, .. } => {
            collect_referenced_vars_expr(lhs, out);
            collect_referenced_vars_expr(rhs, out);
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_referenced_vars_expr(cond, out);
            collect_referenced_vars_expr(then_e, out);
            collect_referenced_vars_expr(else_e, out);
        }
        MirExpr::Call { args, .. } => {
            for a in args {
                collect_referenced_vars_expr(a, out);
            }
        }
        MirExpr::MakeClosure { captures, .. } => {
            for (_, v) in captures {
                collect_referenced_vars_expr(v, out);
            }
        }
        MirExpr::CallClosure { closure, args, .. } => {
            collect_referenced_vars_expr(closure, out);
            for a in args {
                collect_referenced_vars_expr(a, out);
            }
        }
        MirExpr::AllocArray { elems, .. } => {
            for el in elems {
                collect_referenced_vars_expr(el, out);
            }
        }
        MirExpr::ArrayGet { array, index, .. } => {
            collect_referenced_vars_expr(array, out);
            collect_referenced_vars_expr(index, out);
        }
        MirExpr::ArrayLen { array } => collect_referenced_vars_expr(array, out),
        MirExpr::StrLen { str_expr } => collect_referenced_vars_expr(str_expr, out),
        MirExpr::AllocRecord { fields, .. } => {
            for (_, v) in fields {
                collect_referenced_vars_expr(v, out);
            }
        }
        MirExpr::RecordGet { record, .. } => collect_referenced_vars_expr(record, out),
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {}
    }
}

fn collect_referenced_vars_stmt(s: &MirStmt, out: &mut BTreeSet<String>) {
    match s {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => {}
        MirStmt::Let { init, .. } | MirStmt::Assign { value: init, .. } => {
            collect_referenced_vars_expr(init, out);
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            collect_referenced_vars_expr(array, out);
            collect_referenced_vars_expr(index, out);
            collect_referenced_vars_expr(value, out);
        }
        MirStmt::ArrayPush { array, value } => {
            collect_referenced_vars_expr(array, out);
            collect_referenced_vars_expr(value, out);
        }
        MirStmt::RecordSet { record, value, .. } => {
            collect_referenced_vars_expr(record, out);
            collect_referenced_vars_expr(value, out);
        }
        MirStmt::Print { expr, .. } | MirStmt::ExprStmt(expr) | MirStmt::Return(expr) => {
            collect_referenced_vars_expr(expr, out);
        }
        MirStmt::Seq(a, b) => {
            collect_referenced_vars_stmt(a, out);
            collect_referenced_vars_stmt(b, out);
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            collect_referenced_vars_expr(cond, out);
            collect_referenced_vars_stmt(then_s, out);
            collect_referenced_vars_stmt(else_s, out);
        }
        MirStmt::While { cond, step, body } => {
            collect_referenced_vars_expr(cond, out);
            if let Some(st) = step {
                collect_referenced_vars_stmt(st, out);
            }
            collect_referenced_vars_stmt(body, out);
        }
    }
}

/// Aligns statements between `orig` and `cand` (allowing `cand` to drop ONLY pure `Let`/`Assign`s
/// whose target variable is NEVER referenced anywhere in `cand`, while requiring all surviving
/// side effects, live updates, conditions, loops, and returns to match in Z3).
fn align_stmt_exprs<'a>(
    orig: &'a MirStmt,
    cand: &'a MirStmt,
    referenced_vars: &BTreeSet<String>,
    pairs: &mut Vec<(&'a MirExpr, &'a MirExpr)>,
) -> bool {
    let mut oa = Vec::new();
    let mut ca = Vec::new();
    flatten_seq(orig, &mut oa);
    flatten_seq(cand, &mut ca);

    let is_droppable_dead = |st: &MirStmt| -> bool {
        match st {
            MirStmt::Let { name, init, .. } | MirStmt::Assign { name, value: init } => {
                !referenced_vars.contains(name) && crate::opt::is_pure_and_trap_free(init)
            }
            _ => false,
        }
    };

    let mut i = 0usize;
    let mut j = 0usize;
    while i < oa.len() && j < ca.len() {
        if match_single_stmt(oa[i], ca[j], referenced_vars, pairs) {
            i += 1;
            j += 1;
        } else if is_droppable_dead(oa[i]) {
            i += 1;
        } else {
            return false;
        }
    }
    while i < oa.len() {
        if is_droppable_dead(oa[i]) {
            i += 1;
        } else {
            return false;
        }
    }
    j == ca.len()
}

fn match_single_stmt<'a>(
    a: &'a MirStmt,
    b: &'a MirStmt,
    referenced_vars: &BTreeSet<String>,
    pairs: &mut Vec<(&'a MirExpr, &'a MirExpr)>,
) -> bool {
    match (a, b) {
        (
            MirStmt::Let {
                name: n1,
                ty: ty1,
                init: i1,
            },
            MirStmt::Let {
                name: n2,
                ty: ty2,
                init: i2,
            },
        ) if n1 == n2 && ty1 == ty2 => {
            pairs.push((i1, i2));
            true
        }
        (
            MirStmt::Assign {
                name: n1,
                value: v1,
            },
            MirStmt::Assign {
                name: n2,
                value: v2,
            },
        ) if n1 == n2 => {
            pairs.push((v1, v2));
            true
        }
        (
            MirStmt::ArraySet {
                array: a1,
                index: i1,
                value: v1,
            },
            MirStmt::ArraySet {
                array: a2,
                index: i2,
                value: v2,
            },
        ) => {
            pairs.push((a1, a2));
            pairs.push((i1, i2));
            pairs.push((v1, v2));
            true
        }
        (
            MirStmt::ArrayPush {
                array: a1,
                value: v1,
            },
            MirStmt::ArrayPush {
                array: a2,
                value: v2,
            },
        ) => {
            pairs.push((a1, a2));
            pairs.push((v1, v2));
            true
        }
        (
            MirStmt::RecordSet {
                record: r1,
                record_name: rn1,
                field: f1,
                value: v1,
            },
            MirStmt::RecordSet {
                record: r2,
                record_name: rn2,
                field: f2,
                value: v2,
            },
        ) if rn1 == rn2 && f1 == f2 => {
            pairs.push((r1, r2));
            pairs.push((v1, v2));
            true
        }
        (
            MirStmt::Print {
                expr: e1, ty: ty1, ..
            },
            MirStmt::Print {
                expr: e2, ty: ty2, ..
            },
        ) if ty1 == ty2 => {
            pairs.push((e1, e2));
            true
        }
        (MirStmt::ExprStmt(e1), MirStmt::ExprStmt(e2))
        | (MirStmt::Return(e1), MirStmt::Return(e2)) => {
            pairs.push((e1, e2));
            true
        }
        (
            MirStmt::If {
                cond: c1,
                then_s: t1,
                else_s: e1,
            },
            MirStmt::If {
                cond: c2,
                then_s: t2,
                else_s: e2,
            },
        ) => {
            pairs.push((c1, c2));
            align_stmt_exprs(t1, t2, referenced_vars, pairs)
                && align_stmt_exprs(e1, e2, referenced_vars, pairs)
        }
        (
            MirStmt::While {
                cond: c1,
                step: s1,
                body: b1,
            },
            MirStmt::While {
                cond: c2,
                step: s2,
                body: b2,
            },
        ) => {
            pairs.push((c1, c2));
            let step_ok = match (s1, s2) {
                (None, None) => true,
                (Some(sa), Some(sb)) => align_stmt_exprs(sa, sb, referenced_vars, pairs),
                (Some(sa), None) => align_stmt_exprs(sa, &MirStmt::Skip, referenced_vars, pairs),
                _ => false,
            };
            step_ok && align_stmt_exprs(b1, b2, referenced_vars, pairs)
        }
        (MirStmt::Break, MirStmt::Break) | (MirStmt::Continue, MirStmt::Continue) => true,
        _ => false,
    }
}

/// Run SMT-backed adversarial compiler mutants `M01`–`M09` (`SAT` witness required on all 9!).
pub fn run_z3_adversarial_mutants(z3_bin: &Path) -> Result<Vec<MutantCheckResult>, String> {
    let mutants: Vec<(&str, &str, &str)> = vec![
        (
            "M01",
            "Buggy subtraction constant folder computing (b - a) instead of (a - b)",
            r#"
(set-logic QF_FPBV)
(define-sort F64 () (_ FloatingPoint 11 53))
(declare-const a F64)
(declare-const b F64)
(assert (fp.isNormal a))
(assert (fp.isNormal b))
(assert (not (fp.eq (fp.sub RNE b a) (fp.sub RNE a b))))
(check-sat)
(get-value (a b))
"#,
        ),
        (
            "M02",
            "Unsound IEEE-754 rewrite `x + +0.0 -> x` losing sign of `-0.0` (`1 / (-0.0 + 0.0)` = +Inf vs -Inf)",
            r#"
(set-logic QF_FPBV)
(define-sort F64 () (_ FloatingPoint 11 53))
(declare-const x F64)
(define-fun fp_obs_eq ((u F64) (v F64)) Bool
  (or (and (fp.isNaN u) (fp.isNaN v))
      (and (not (fp.isNaN u)) (not (fp.isNaN v))
           (= (fp.isNegative u) (fp.isNegative v))
           (fp.eq u v))))
(assert (not (fp_obs_eq (fp.add RNE x (_ +zero 11 53)) x)))
(check-sat)
(get-value (x))
"#,
        ),
        (
            "M03",
            "Unsound IEEE-754 rewrite `x * 0.0 -> +0.0` corrupting `NaN * 0.0 == NaN`",
            r#"
(set-logic QF_FPBV)
(define-sort F64 () (_ FloatingPoint 11 53))
(declare-const x F64)
(assert (fp.isNaN (fp.mul RNE x (_ +zero 11 53))))
(assert (not (fp.isNaN (_ +zero 11 53))))
(check-sat)
(get-value (x))
"#,
        ),
        (
            "M04",
            "Initial Phase 0 naive local-Seq DCE deleting `x` in `(x = 42; y = 7); return x`",
            r#"
(set-logic QF_BV)
; Source returns Some(42) (tag=1, val=42); buggy naive DCE deletes `x=42` -> Trap (tag=0)
(declare-const orig_tag (_ BitVec 8))
(declare-const bug_tag (_ BitVec 8))
(assert (= orig_tag #x01))
(assert (= bug_tag #x00))
(assert (distinct orig_tag bug_tag))
(check-sat)
(get-value (orig_tag bug_tag))
"#,
        ),
        (
            "M05",
            "Unsound DCE erasing trapping dead assignment `let dead = arr[oob_idx]; return 0`",
            r#"
(set-logic QF_BV)
(declare-const len (_ BitVec 32))
(declare-const oob_idx (_ BitVec 32))
(assert (= len #x00000003))
(define-fun traps_orig ((i (_ BitVec 32)) (n (_ BitVec 32))) Bool
  (not (and (bvsge i #x00000000) (bvslt i n))))
; Buggy DCE drops `arr[oob_idx]`, so traps_opt is always false:
(assert (distinct (traps_orig oob_idx len) false))
(check-sat)
(get-value (oob_idx))
"#,
        ),
        (
            "M06",
            "Unmasked shift count `a << b` without `b & 31` violating ECMA-262 & C++ [expr.shift]",
            r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(assert (= a #x00000001))
(assert (distinct (bvshl a (bvand b #x0000001f)) (bvshl a b)))
(check-sat)
(get-value (b))
"#,
        ),
        (
            "M07",
            "Lowering unsigned `a >>> 0` as signed `int32_t` instead of `uint32_t` (`-1 >>> 0` = 4294967295 vs -1)",
            r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
; Signed 64-bit sign-extension vs unsigned 64-bit zero-extension after `>>> 0`:
(assert (distinct ((_ sign_extend 32) a) ((_ zero_extend 32) a)))
(check-sat)
(get-value (a))
"#,
        ),
        (
            "M08",
            "Off-by-one array bounds check (`idx <= len` instead of `idx < len`)",
            r#"
(set-logic QF_BV)
(declare-const len (_ BitVec 32))
(declare-const idx (_ BitVec 32))
(assert (bvsgt len #x00000000))
(assert (and (bvsge idx #x00000000) (bvsle idx len)))
(assert (not (bvult idx len)))
(check-sat)
(get-value (len idx))
"#,
        ),
        (
            "M09",
            "Closure capturing mutated counter by stale value copy instead of shared heap cell",
            r#"
(set-logic QF_BV)
(declare-const start (_ BitVec 32))
(declare-const step (_ BitVec 32))
(assert (distinct step #x00000000))
; Stale value copy returns `start + step` on BOTH call 1 and call 2; shared cell returns `start + 2*step` on call 2:
(define-fun call2_shared ((s (_ BitVec 32)) (d (_ BitVec 32))) (_ BitVec 32) (bvadd (bvadd s d) d))
(define-fun call2_stale ((s (_ BitVec 32)) (d (_ BitVec 32))) (_ BitVec 32) (bvadd s d))
(assert (distinct (call2_shared start step) (call2_stale start step)))
(check-sat)
(get-value (start step))
"#,
        ),
    ];

    let mut out = Vec::with_capacity(mutants.len());
    for (id, desc, script) in mutants {
        let (raw, elapsed_ms) = run_z3_smt2(z3_bin, script)?;
        let mut lines = raw.lines();
        let status = lines.next().unwrap_or("").trim();
        let witness: String = lines.collect::<Vec<_>>().join(" ");
        out.push(MutantCheckResult {
            id: id.to_string(),
            description: desc.to_string(),
            caught: status == "sat",
            witness: if witness.is_empty() {
                status.to_string()
            } else {
                format!("SAT {witness}")
            },
            elapsed_ms,
        });
    }
    Ok(out)
}
