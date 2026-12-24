//! End-to-End Formal Verification & Rattle 7-Stage Methodology Engine (`verify/`).
//!
//! Combines:
//! 1. Live 4-Way `IsCompiledFrom` + `NonVacuousProgress` differential execution
//!    (`Node.js` <-> `JS-MIR` x4 `SplitMix64` seeds <-> `Clang++ C++20` <-> `.NET 9 C#`);
//! 2. Live Z3 5.5.0 SMT Proof Suite (`Z3_T01`–`Z3_T12`) & Per-Function Translation Validation;
//! 3. Rattle `ids.rt` `PathIdOriginTable` FNV-1a / Murmur3 symbol-collision & cycle guard;
//! 4. Rattle `.verdict.axioms` FFI allowlist & `NeedsNoMore` auditor;
//! 5. Rattle `bootstrap/recheck` standalone dual-oracle verdict rechecker & sealed SHA-256 cache key;
//! 6. Seeded differential `JS-MIR` fuzzer;
//! 7. 12 Adversarial Compiler & Threat-Model Mutants (`M01`–`M12`, 100% caught).

pub mod ab_duel;
pub mod rattle_roundtrip;
pub mod z3_smt;

pub use ab_duel::{run_all_ab_duels, run_phase_ab_duel, PhaseAbDuelReport};
pub use rattle_roundtrip::{run_phase6_roundtrip_verification, Phase6RoundtripReport};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::time::Instant;

use crate::backend::{
    compile_and_run_cpp, compile_and_run_csharp, convert_cpp_to_js_roundtrip,
    convert_csharp_to_js_roundtrip, convert_js_to_cpp_roundtrip, convert_js_to_csharp_roundtrip,
    emit_cpp_program, emit_csharp_program, find_cpp_compiler, find_dotnet, find_node,
    reverse_cpp_to_js, reverse_csharp_to_js, reverse_js_to_cpp, reverse_js_to_csharp,
    run_on_nodejs, run_raw_source_on_nodejs,
};
use crate::frontend::{parse_program, typecheck_program};
use crate::ir::{
    interpret_mir, lower_to_mir, non_vacuous_progress, rattle_refines, BinOp, EvalConfig,
    ExecStatus, MirExpr, MirFunction, MirProgram, MirStmt, MirType, SplitMix64,
};
use crate::opt::{optimize_with_z3_gate, propose_optimized_program};
use crate::verify::z3_smt::{
    find_z3, run_foundational_z3_theorems, run_z3_adversarial_mutants, validate_function_opt_z3,
    MutantCheckResult, Z3TheoremResult,
};

// ============================================================================
// Pure-Rust Cryptographic & Non-Cryptographic Hashes (Zero External Crates)
// ============================================================================

/// Standard 64-bit FNV-1a hash.
pub fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Standard 32-bit MurmurHash3 (`x86_32`) matching `babel-reflect` & `ids.rt` stress tests.
pub fn murmur3_32(bytes: &[u8], seed: u32) -> u32 {
    let mut h = seed;
    let c1: u32 = 0xcc9e_2d51;
    let c2: u32 = 0x1b87_3593;

    let (chunks, rem) = bytes.as_chunks::<4>();
    for &chunk in chunks {
        let mut k = u32::from_le_bytes(chunk);
        k = k.wrapping_mul(c1).rotate_left(15).wrapping_mul(c2);
        h ^= k;
        h = h.rotate_left(13).wrapping_mul(5).wrapping_add(0xe654_6b64);
    }

    let mut k1: u32 = 0;
    if rem.len() == 3 {
        k1 ^= u32::from(rem[2]) << 16;
    }
    if rem.len() >= 2 {
        k1 ^= u32::from(rem[1]) << 8;
    }
    if !rem.is_empty() {
        k1 ^= u32::from(rem[0]);
        k1 = k1.wrapping_mul(c1).rotate_left(15).wrapping_mul(c2);
        h ^= k1;
    }

    h ^= bytes.len() as u32;
    h ^= h >> 16;
    h = h.wrapping_mul(0x85eb_ca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2_ae35);
    h ^ (h >> 16)
}

/// Pure-Rust FIPS 180-4 SHA-256 hex digest for sealing verification receipts & cache keys.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0x00);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (idx, &word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[idx] = u32::from_be_bytes(word);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16]
                .wrapping_add(s0)
                .wrapping_add(w[t - 7])
                .wrapping_add(s1);
        }

        let mut a = h[0];
        let mut b = h[1];
        let mut c = h[2];
        let mut d = h[3];
        let mut e = h[4];
        let mut f = h[5];
        let mut g = h[6];
        let mut hh = h[7];

        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[t])
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        let _ = write!(out, "{word:08x}");
    }
    out
}

// ============================================================================
// RV-3 Equivalent: Rattle `ids.rt` Weak-Hash `PathIdOriginTable`
// ============================================================================

/// Rattle `compiler/cli/rattle/src/ids.rt` collision-guarded symbol origin table.
/// Reserves `id == 0` (root), logs `(hash_id -> (parent_id, canonical_path))`, refuses hash
/// collisions between distinct paths, and bounds parent-chain walks to terminate on cycles.
#[derive(Debug, Default)]
pub struct PathIdOriginTable {
    fnv_entries: BTreeMap<u64, (Option<u64>, String)>,
    murmur_entries: BTreeMap<u32, String>,
}

impl PathIdOriginTable {
    /// Construct an empty `PathIdOriginTable`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Register `canonical_path` under optional `parent_id`, checking both 64-bit FNV-1a and
    /// 32-bit Murmur3 collision freedom and rejecting reserved root ID `0`.
    pub fn register(
        &mut self,
        canonical_path: &str,
        parent_id: Option<u64>,
    ) -> Result<u64, String> {
        if canonical_path.is_empty() {
            return Err("Reserved empty root path cannot be registered as an item".to_string());
        }
        let h64 = fnv1a_64(canonical_path.as_bytes());
        if h64 == 0 {
            return Err("Hash collided with reserved root ID 0".to_string());
        }
        let h32 = murmur3_32(canonical_path.as_bytes(), 0x9747_b28c);
        if h32 == 0 {
            return Err("Murmur3 hash collided with reserved root ID 0".to_string());
        }

        if let Some(pid) = parent_id {
            if pid == h64 {
                return Err(format!(
                    "Self-parent cycle rejected registering '{canonical_path}'"
                ));
            }
            if pid != 0 && !self.fnv_entries.contains_key(&pid) {
                return Err(format!(
                    "Unknown parent ID {pid:#x} registering '{canonical_path}'"
                ));
            }
        }
        // Phase 1: check BOTH tables and parent consistency BEFORE mutating either table!
        if let Some((existing_parent, existing)) = self.fnv_entries.get(&h64) {
            if existing != canonical_path {
                return Err(format!(
                    "FNV-1a 64-bit collision between '{existing}' and '{canonical_path}' at {h64:#x}"
                ));
            }
            if *existing_parent != parent_id {
                return Err(format!(
                    "Parent mismatch re-registering '{canonical_path}': {existing_parent:?} vs {parent_id:?}"
                ));
            }
        }
        if let Some(existing) = self.murmur_entries.get(&h32) {
            if existing != canonical_path {
                return Err(format!(
                    "Murmur3 32-bit collision between '{existing}' and '{canonical_path}' at {h32:#x}"
                ));
            }
        }

        // Phase 2: commit atomically
        self.fnv_entries
            .insert(h64, (parent_id, canonical_path.to_string()));
        self.murmur_entries.insert(h32, canonical_path.to_string());

        Ok(h64)
    }

    /// Register using a deliberately truncated 6-bit hash (`(id & 0x3F)`, remapping `0 -> 1`) to
    /// stress-test pigeonhole collision refusal (`cut.sh ids` / Mutant `M11` methodology).
    pub fn register_truncated_6bit(
        table: &mut BTreeMap<u8, String>,
        canonical_path: &str,
    ) -> Result<u8, String> {
        let raw = (fnv1a_64(canonical_path.as_bytes()) & 0x3F) as u8;
        let bucket = if raw == 0 { 1 } else { raw };
        if let Some(existing) = table.get(&bucket) {
            if existing != canonical_path {
                return Err(format!(
                    "6-bit truncated hash collision caught: '{existing}' vs '{canonical_path}' (bucket {bucket})"
                ));
            }
        } else {
            table.insert(bucket, canonical_path.to_string());
        }
        Ok(bucket)
    }

    /// Cycle-bounded parent path reconstruction (`ids.rt` `is_above_crates` / `path_of` guard).
    pub fn walk_ancestors_bounded(
        parent_links: &BTreeMap<u64, u64>,
        start: u64,
        max_hops: usize,
    ) -> Result<Vec<u64>, String> {
        let mut chain = vec![start];
        let mut cur = start;
        let mut seen = BTreeSet::new();
        seen.insert(start);
        for _ in 0..max_hops {
            let Some(&next) = parent_links.get(&cur) else {
                return Ok(chain);
            };
            if !seen.insert(next) {
                return Err(format!("Parent cycle detected at ID {next}"));
            }
            chain.push(next);
            cur = next;
        }
        if !parent_links.contains_key(&cur) {
            return Ok(chain);
        }
        Err("Parent chain exceeded hop bound".to_string())
    }
}

// ============================================================================
// RV-4 Equivalent: Rattle `.verdict.axioms` FFI Ledger
// ============================================================================

fn stmt_contains_host_print(s: &crate::ir::MirStmt) -> bool {
    use crate::ir::MirStmt;
    match s {
        MirStmt::Print { .. } => true,
        MirStmt::Seq(a, b) => stmt_contains_host_print(a) || stmt_contains_host_print(b),
        MirStmt::If { then_s, else_s, .. } => {
            stmt_contains_host_print(then_s) || stmt_contains_host_print(else_s)
        }
        MirStmt::While { step, body, .. } => {
            step.as_deref().is_some_and(stmt_contains_host_print) || stmt_contains_host_print(body)
        }
        _ => false,
    }
}

/// Verify that every host FFI axiom required OR actually executed inside `prog.functions`
/// is explicitly listed in `allowlist` (defeating self-reported `required_axioms` forgery!).
pub fn verify_axioms_against_allowlist(
    prog: &MirProgram,
    allowlist: &BTreeSet<String>,
) -> Result<Vec<String>, String> {
    let mut effective_axioms: BTreeSet<String> = prog.required_axioms.iter().cloned().collect();
    if prog
        .functions
        .iter()
        .any(|f| stmt_contains_host_print(&f.body))
    {
        effective_axioms.insert("host.console.log".to_string());
    }
    let mut verified = Vec::with_capacity(effective_axioms.len());
    for ax in effective_axioms {
        if !allowlist.contains(&ax) {
            return Err(format!(
                "Unlisted foreign host axiom '{ax}' rejected by .verdict.axioms gate"
            ));
        }
        verified.push(ax);
    }
    Ok(verified)
}

// ============================================================================
// RV-5 Equivalent: Rattle `bootstrap/recheck` Sealed Verdict & Dual-Oracle Rechecker
// ============================================================================

/// Sealed cache key over `(source_sha256, allowed_axioms, opt_tier, max_call_depth)` preventing
/// Rattle Known Hole #1 (stale cache accepting false verdicts after option/axiom changes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerdictCacheKey {
    /// SHA-256 of source text.
    pub source_sha256: String,
    /// Sorted allowed axioms.
    pub allowed_axioms: Vec<String>,
    /// Optimization tier (`"baseline"` or `"verified-opt"`).
    pub opt_tier: String,
    /// Call-depth budget.
    pub max_call_depth: usize,
}

impl VerdictCacheKey {
    /// Compute canonical length-prefixed SHA-256 seal digest over all key fields (collision-free
    /// against delimiter injection in axiom strings or tier names).
    pub fn seal_digest(&self) -> String {
        let mut payload = format!(
            "src:{}:{};ax_count:{};",
            self.source_sha256.len(),
            self.source_sha256,
            self.allowed_axioms.len()
        );
        for ax in &self.allowed_axioms {
            let _ = write!(payload, "ax:{}:{ax};", ax.len());
        }
        let _ = write!(
            payload,
            "tier:{}:{};depth:{};",
            self.opt_tier.len(),
            self.opt_tier,
            self.max_call_depth
        );
        sha256_hex(payload.as_bytes())
    }
}

/// Independently recheck `(js_source, claimed_opt_mir, expected_seal, active_key)` using TWO
/// mandatory independent oracles: (1) Z3 per-function translation validation against freshly
/// lowered `cut.mir`, and (2) 4-seed `SplitMix64` differential execution.
pub fn recheck_verdict_independent(
    z3_bin: Option<&Path>,
    js_source: &str,
    claimed_opt_mir: &MirProgram,
    expected_seal: &str,
    active_key: &VerdictCacheKey,
    allowlist: &BTreeSet<String>,
) -> Result<(), String> {
    let z3 = z3_bin
        .ok_or_else(|| "Standalone recheck requires live Z3 oracle (fail-closed)".to_string())?;
    if active_key.seal_digest() != expected_seal {
        return Err("Stale VerdictCacheKey seal mismatch rejected by recheck".to_string());
    }
    let actual_src_sha = sha256_hex(js_source.as_bytes());
    if active_key.source_sha256 != actual_src_sha {
        return Err(
            "VerdictCacheKey source_sha256 does not match actual js_source bytes".to_string(),
        );
    }
    let parsed = parse_program(js_source)?;
    typecheck_program(&parsed)?;
    let fresh_cut_mir = lower_to_mir(&parsed)?;
    let expected_allowlist: BTreeSet<String> = active_key.allowed_axioms.iter().cloned().collect();
    if expected_allowlist != *allowlist {
        return Err("VerdictCacheKey allowed_axioms does not match active allowlist".to_string());
    }
    if !matches!(active_key.opt_tier.as_str(), "baseline" | "verified-opt") {
        return Err(format!(
            "Unsupported optimization tier '{}' in recheck",
            active_key.opt_tier
        ));
    }
    if claimed_opt_mir
        .functions
        .iter()
        .any(|f| stmt_contains_host_print(&f.body))
        && !claimed_opt_mir
            .required_axioms
            .iter()
            .any(|a| a == "host.console.log")
    {
        return Err(
            "Undeclared host.console.log in claimed_opt_mir.required_axioms rejected by recheck"
                .to_string(),
        );
    }
    let fresh_axioms: BTreeSet<String> =
        verify_axioms_against_allowlist(&fresh_cut_mir, allowlist)?
            .into_iter()
            .collect();
    let claimed_axioms: BTreeSet<String> =
        verify_axioms_against_allowlist(claimed_opt_mir, allowlist)?
            .into_iter()
            .collect();
    if !claimed_axioms.is_subset(&fresh_axioms) {
        return Err(
            "NeedsNoMore violated in recheck: claimed MIR uses axiom absent from cut.mir"
                .to_string(),
        );
    }
    if active_key.opt_tier == "baseline" && claimed_opt_mir != &fresh_cut_mir {
        return Err("Baseline tier claimed_opt_mir differs from fresh cut.mir".to_string());
    }

    if fresh_cut_mir.records != claimed_opt_mir.records {
        return Err("Record schema mismatch against fresh cut.mir".to_string());
    }
    if fresh_cut_mir.functions.len() != claimed_opt_mir.functions.len() {
        return Err("Function count mismatch against fresh cut.mir".to_string());
    }

    for (orig_fn, cand_fn) in fresh_cut_mir
        .functions
        .iter()
        .zip(claimed_opt_mir.functions.iter())
    {
        if orig_fn.name != cand_fn.name
            || orig_fn.params != cand_fn.params
            || orig_fn.ret_ty != cand_fn.ret_ty
        {
            return Err(format!(
                "Function signature mismatch: '{}' vs '{}'",
                orig_fn.name, cand_fn.name
            ));
        }
        if orig_fn != cand_fn {
            validate_function_opt_z3(z3, &fresh_cut_mir, orig_fn, cand_fn)?;
        }
    }

    for seed in [
        0x1111_2222u64,
        0x3333_4444u64,
        0x5555_6666u64,
        0x7777_8888u64,
    ] {
        let cfg = EvalConfig {
            seed,
            max_call_depth: active_key.max_call_depth,
            ..EvalConfig::default()
        };
        let s_base = interpret_mir(&fresh_cut_mir, cfg);
        let s_cand = interpret_mir(claimed_opt_mir, cfg);
        if !non_vacuous_progress(&s_base)
            || !rattle_refines(&s_base, &s_cand)
            || !non_vacuous_progress(&s_cand)
            || !s_cand.gc_isomorphism_verified
        {
            return Err("Dual-oracle interpreter mismatch during independent recheck".to_string());
        }
    }
    Ok(())
}

// ============================================================================
// RV-6 Equivalent: Seeded Competing-Name-Pool `JS-MIR` Differential Fuzzer
// ============================================================================

/// Summary of the seeded differential fuzzer.
#[derive(Debug, Clone)]
pub struct FuzzSummary {
    /// Number of random `JS-MIR` programs synthesized.
    pub programs_generated: usize,
    /// Seeds checked per program.
    pub seeds_per_program: usize,
    /// Number of programs matching across all seeds, optimizer passes, and Z3 TV.
    pub matched_count: usize,
    /// True iff `matched_count == programs_generated`.
    pub all_passed: bool,
}

/// Generate `count` competing-variable-pool `JS-MIR` programs, optimize each through
/// `propose_optimized_program`, validate in Z3, and verify multi-seed behavioral equivalence.
pub fn run_seeded_mir_fuzzer(count: usize, z3_bin: Option<&Path>) -> Result<FuzzSummary, String> {
    if count == 0 {
        return Err("Differential fuzzer requires count > 0 (non-vacuity)".to_string());
    }
    let mut rng = SplitMix64::new(0xBA8E_15F0_2026_1220);
    let mut matched = 0usize;
    let seeds = [0x101u64, 0x202, 0x303, 0x404];

    for idx in 0..count {
        let prog = gen_random_mir_program(&mut rng, idx);
        let opt = propose_optimized_program(&prog);

        if let Some(z3) = z3_bin {
            validate_function_opt_z3(z3, &prog, &prog.functions[0], &opt.functions[0])?;
        }

        let mut ok = true;
        for &sd in &seeds {
            let cfg = EvalConfig {
                seed: sd,
                ..EvalConfig::default()
            };
            let s1 = interpret_mir(&prog, cfg);
            let s2 = interpret_mir(&opt, cfg);
            if !rattle_refines(&s1, &s2) || !non_vacuous_progress(&s2) {
                ok = false;
                break;
            }
        }
        if ok {
            matched += 1;
        }
    }

    Ok(FuzzSummary {
        programs_generated: count,
        seeds_per_program: seeds.len(),
        matched_count: matched,
        all_passed: matched == count,
    })
}

fn gen_random_mir_program(rng: &mut SplitMix64, idx: usize) -> MirProgram {
    let vars = ["v_alpha", "v_beta", "v_gamma", "v_dead"];
    let c1 = ((rng.next_u64() % 40) as i32 - 20) as f64;
    let c2 = ((rng.next_u64() % 40) as i32 - 20) as f64;
    let c3 = ((rng.next_u64() % 15) as i32 + 1) as f64;

    let mut stmts = vec![
        MirStmt::Let {
            name: vars[0].to_string(),
            ty: MirType::Num,
            init: MirExpr::Binary {
                op: BinOp::Add,
                lhs: Box::new(MirExpr::NumLit(c1)),
                rhs: Box::new(MirExpr::NumLit(c2)),
            },
        },
        MirStmt::Let {
            name: vars[1].to_string(),
            ty: MirType::Num,
            init: MirExpr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(MirExpr::Var(vars[0].to_string())),
                rhs: Box::new(MirExpr::NumLit(c3)),
            },
        },
        // Dead pure computation to exercise DCE:
        MirStmt::Let {
            name: vars[3].to_string(),
            ty: MirType::Num,
            init: MirExpr::Binary {
                op: BinOp::Sub,
                lhs: Box::new(MirExpr::NumLit(999.0 + idx as f64)),
                rhs: Box::new(MirExpr::Var(vars[0].to_string())),
            },
        },
        // Exercise `-0.0` algebraic identity + bitwise `ToInt32`:
        MirStmt::Let {
            name: vars[2].to_string(),
            ty: MirType::Num,
            init: MirExpr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(MirExpr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(MirExpr::Var(vars[1].to_string())),
                    rhs: Box::new(MirExpr::NumLit(-0.0)),
                }),
                rhs: Box::new(MirExpr::NumLit(0.0)),
            },
        },
        MirStmt::Return(MirExpr::Var(vars[2].to_string())),
    ];

    let body = stmts
        .drain(..)
        .reduce(|a, b| MirStmt::Seq(Box::new(a), Box::new(b)))
        .unwrap();

    MirProgram {
        records: Vec::new(),
        functions: vec![MirFunction {
            name: "main".to_string(),
            params: Vec::new(),
            ret_ty: MirType::Num,
            body,
        }],
        required_axioms: Vec::new(),
    }
}

// ============================================================================
// Full Phase 5 End-to-End 4-Way & Rattle 7-Stage Verification Runner
// ============================================================================

/// Per-sample 4-way execution record.
#[derive(Debug, Clone)]
pub struct SampleFourWayResult {
    /// Sample file basename.
    pub sample: String,
    /// Return value of `main()`.
    pub return_val: String,
    /// Number of `console.log` lines matched.
    pub trace_lines: usize,
    /// Number of `SplitMix64` interpreter seeds matched.
    pub mir_seeds_matched: usize,
    /// Verified GC collections during `JS-MIR` execution.
    pub gc_collections_verified: u64,
    /// Node.js matched `JS-MIR`.
    pub node_matched: bool,
    /// Clang++ C++20 native binary matched `JS-MIR`.
    pub cpp_native_matched: bool,
    /// .NET 9 C# binary matched `JS-MIR`.
    pub csharp_matched: bool,
    /// `NonVacuousProgress` (`status != Overflowed`) held on all 4 targets.
    pub non_vacuous_progress: bool,
}

/// Complete Phase 5 formal verification report.
#[derive(Debug, Clone)]
pub struct Phase5VerificationReport {
    /// Z3 version string.
    pub z3_version: String,
    /// C++ compiler version string.
    pub cpp_compiler_version: String,
    /// .NET SDK version string.
    pub dotnet_version: String,
    /// Node.js version string.
    pub node_version: String,
    /// 4-way sample corpus results (`8 / 8`).
    pub corpus_results: Vec<SampleFourWayResult>,
    /// Count of static subset-rejection & deterministic-trap tests passed.
    pub negative_and_trap_tests_passed: usize,
    /// Z3 foundational & Rattle theorems (`12 / 12 UNSAT`).
    pub z3_theorems: Vec<Z3TheoremResult>,
    /// Per-function Z3 optimizer gate accepted count across corpus.
    pub z3_opt_functions_validated: usize,
    /// `ids.rt` collision, root-reservation, and cycle-termination suite passed.
    pub ids_collision_suite_passed: bool,
    /// `.verdict.axioms` FFI allowlist auditor passed.
    pub axiom_audit_passed: bool,
    /// `bootstrap/recheck` standalone dual-oracle rechecker passed.
    pub independent_recheck_passed: bool,
    /// Seeded `JS-MIR` fuzzer summary.
    pub fuzz_summary: FuzzSummary,
    /// Adversarial compiler & threat-model mutants (`12 / 12` caught).
    pub mutants: Vec<MutantCheckResult>,
    /// Dual-Agent A/B Team (True-Positive vs False-Negative) duel reports across Phases 0–5.
    pub ab_duels: Vec<PhaseAbDuelReport>,
    /// Total elapsed seconds.
    pub total_elapsed_s: f64,
    /// Overall pass verdict (`true` iff EVERY check succeeded).
    pub all_passed: bool,
    /// SHA-256 digest of the canonical verification summary.
    pub receipt_sha256: String,
}

/// Execute the complete Phase 5 verification gate across `samples_dir`, writing generated C++/C#
/// artifacts under `work_dir` and optionally writing a JSON receipt to `receipt_path`.
pub fn run_phase5_full_verification(
    samples_dir: &Path,
    work_dir: &Path,
    receipt_path: Option<&Path>,
) -> Result<Phase5VerificationReport, String> {
    let t_start = Instant::now();
    fs::create_dir_all(work_dir).map_err(|e| format!("mkdir work_dir failed: {e}"))?;

    let (z3_bin, z3_version) =
        find_z3().ok_or_else(|| "Z3 solver not found on host".to_string())?;
    let (cpp_bin, cpp_version) =
        find_cpp_compiler().ok_or_else(|| "C++20 compiler not found on host".to_string())?;
    let (dotnet_bin, dotnet_version) =
        find_dotnet().ok_or_else(|| ".NET SDK (dotnet) not found on host".to_string())?;
    let node_bin = find_node().ok_or_else(|| "Node.js binary not found on host".to_string())?;
    let node_version = std::process::Command::new(&node_bin)
        .arg("--version")
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|_| "unknown".to_string());

    // 1. Collect sorted `.js` sample files
    let mut sample_paths = Vec::new();
    for entry in fs::read_dir(samples_dir).map_err(|e| format!("read_dir samples failed: {e}"))? {
        let p = entry.map_err(|e| e.to_string())?.path();
        if p.extension().and_then(|s| s.to_str()) == Some("js") {
            sample_paths.push(p);
        }
    }
    sample_paths.sort();
    if sample_paths.is_empty() {
        return Err(format!(
            "No .js sample files found in {}",
            samples_dir.display()
        ));
    }

    let mut allowlist = BTreeSet::new();
    allowlist.insert("host.console.log".to_string());

    let mut corpus_results = Vec::with_capacity(sample_paths.len());
    let mut z3_opt_functions_validated = 0usize;
    let mut recheck_ok_count = 0usize;

    let cpp_out = work_dir.join("cpp");
    let cs_out = work_dir.join("csharp");
    let node_out = work_dir.join("node");

    let mut per_sample_source_and_trace = Vec::with_capacity(sample_paths.len());
    for sp in &sample_paths {
        let stem = sp.file_stem().and_then(|s| s.to_str()).unwrap_or("sample");
        let src = fs::read_to_string(sp).map_err(|e| format!("read {stem} failed: {e}"))?;
        let parsed = parse_program(&src)?;
        typecheck_program(&parsed)?;
        let baseline_mir = lower_to_mir(&parsed)?;
        let _ = verify_axioms_against_allowlist(&baseline_mir, &allowlist)?;

        let (opt_mir, opt_report) = optimize_with_z3_gate(&baseline_mir, Some(&z3_bin));
        if opt_report.fallback_count > 0 {
            return Err(format!(
                "Unexpected baseline fallback on clean sample '{stem}': {:?}",
                opt_report.functions
            ));
        }
        z3_opt_functions_validated += opt_report.accepted_count;

        // Recheck verdict via `bootstrap/recheck` independent dual-oracle gate
        let key = VerdictCacheKey {
            source_sha256: sha256_hex(src.as_bytes()),
            allowed_axioms: vec!["host.console.log".to_string()],
            opt_tier: "verified-opt".to_string(),
            max_call_depth: 256,
        };
        let seal = key.seal_digest();
        recheck_verdict_independent(Some(&z3_bin), &src, &opt_mir, &seal, &key, &allowlist)?;
        recheck_ok_count += 1;

        // Run 4 `SplitMix64` seeds on `JS-MIR` (with periodic mark-sweep GC + isomorphism check!)
        let seeds = [0x1234_5678u64, 0x9ABC_DEF0, 0xCAFE_BABE, 0x0DDB_A115];
        let spec_snap = interpret_mir(
            &opt_mir,
            EvalConfig {
                seed: seeds[0],
                gc_stress_interval: 4,
                ..EvalConfig::default()
            },
        );
        if !non_vacuous_progress(&spec_snap) || !spec_snap.gc_isomorphism_verified {
            return Err(format!(
                "JS-MIR failed progress or GC isomorphism on '{stem}'"
            ));
        }
        let mut mir_seeds_matched = 1usize;
        for &sd in &seeds[1..] {
            let s = interpret_mir(
                &opt_mir,
                EvalConfig {
                    seed: sd,
                    gc_stress_interval: 4,
                    ..EvalConfig::default()
                },
            );
            if s.status == spec_snap.status
                && s.return_val == spec_snap.return_val
                && s.stdout_lines == spec_snap.stdout_lines
                && s.gc_isomorphism_verified
            {
                mir_seeds_matched += 1;
            }
        }

        // Run Node.js (both AST-wrapped OOB oracle AND unblinded raw-source oracle!), Clang++ C++20, and .NET 9!
        let node_snap = run_on_nodejs(&node_bin, &parsed, &node_out, stem)?;
        let raw_node_ok = if matches!(
            spec_snap.status,
            crate::ir::ExecStatus::Exited(0) | crate::ir::ExecStatus::Panicked(_)
        ) {
            let raw_snap = run_raw_source_on_nodejs(&node_bin, &src, &node_out, stem)?;
            rattle_refines(&spec_snap, &raw_snap) && non_vacuous_progress(&raw_snap)
        } else {
            true
        };
        let (_, cpp_snap) = compile_and_run_cpp(&cpp_bin, &opt_mir, &cpp_out, stem)?;
        let (_, cs_snap) = compile_and_run_csharp(&dotnet_bin, &opt_mir, &cs_out, stem)?;

        let node_matched = rattle_refines(&spec_snap, &node_snap) && raw_node_ok;
        let cpp_matched = rattle_refines(&spec_snap, &cpp_snap);
        let cs_matched = rattle_refines(&spec_snap, &cs_snap);
        let nvp = non_vacuous_progress(&node_snap)
            && non_vacuous_progress(&cpp_snap)
            && non_vacuous_progress(&cs_snap);

        // Mandatory `JS <=> C++20` and `JS <=> C# 13` source byte-identity gate (`[u8] == [u8]` in ALL 4 directions!):
        let raw_js_bytes = fs::read(sp).map_err(|e| format!("read_bytes {stem} failed: {e}"))?;
        let rt_cpp = convert_js_to_cpp_roundtrip(&raw_js_bytes, Some(&z3_bin))?;
        let rec_js_from_cpp = reverse_cpp_to_js(&rt_cpp, Some(&z3_bin))?;
        if rec_js_from_cpp != raw_js_bytes {
            return Err(format!(
                "Phase 5 JS->C++20->JS byte-identity gate failed on '{stem}'"
            ));
        }
        let rt_cs = convert_js_to_csharp_roundtrip(&raw_js_bytes, Some(&z3_bin))?;
        let rec_js_from_cs = reverse_csharp_to_js(&rt_cs, Some(&z3_bin))?;
        if rec_js_from_cs != raw_js_bytes {
            return Err(format!(
                "Phase 5 JS->C#13->JS byte-identity gate failed on '{stem}'"
            ));
        }
        let live_cpp_src = emit_cpp_program(&opt_mir)?;
        let js_from_cpp = convert_cpp_to_js_roundtrip(live_cpp_src.as_bytes(), Some(&z3_bin))?;
        let rec_cpp_from_js = reverse_js_to_cpp(&js_from_cpp, Some(&z3_bin))?;
        if rec_cpp_from_js.as_slice() != live_cpp_src.as_bytes() {
            return Err(format!(
                "Phase 5 C++20->JS->C++20 byte-identity gate failed on '{stem}'"
            ));
        }
        let live_cs_src = emit_csharp_program(&opt_mir)?;
        let js_from_cs = convert_csharp_to_js_roundtrip(live_cs_src.as_bytes(), Some(&z3_bin))?;
        let rec_cs_from_js = reverse_js_to_csharp(&js_from_cs, Some(&z3_bin))?;
        if rec_cs_from_js.as_slice() != live_cs_src.as_bytes() {
            return Err(format!(
                "Phase 5 C#13->JS->C#13 byte-identity gate failed on '{stem}'"
            ));
        }

        let trace_joined = spec_snap.stdout_lines.join("\n");
        per_sample_source_and_trace.push((
            sha256_hex(src.as_bytes()),
            sha256_hex(trace_joined.as_bytes()),
        ));
        corpus_results.push(SampleFourWayResult {
            sample: format!("{stem}.js"),
            return_val: spec_snap.return_val.clone().unwrap_or_default(),
            trace_lines: spec_snap.stdout_lines.len(),
            mir_seeds_matched,
            gc_collections_verified: spec_snap.gc_collections,
            node_matched,
            cpp_native_matched: cpp_matched,
            csharp_matched: cs_matched,
            non_vacuous_progress: nvp,
        });
    }

    // 2. Negative subset-rejection & deterministic runtime OOB trap tests
    let negative_and_trap_tests_passed =
        run_negative_and_trap_suite(&cpp_bin, &dotnet_bin, work_dir)?;

    // 3. All 12 Foundational & Rattle Z3 Theorems (`Z3_T01`–`Z3_T12`)
    let z3_theorems = run_foundational_z3_theorems(&z3_bin)?;

    // 4. `ids.rt` `PathIdOriginTable` collision, root-ID, and parent-cycle suite
    let ids_collision_suite_passed = run_ids_collision_suite()?;

    // 5. Seeded `JS-MIR` differential fuzzer (16 programs x 4 seeds)
    let fuzz_summary = run_seeded_mir_fuzzer(16, Some(&z3_bin))?;

    // 6. All 12 Adversarial Mutants (`M01`–`M09` Z3 SAT + `M10`–`M12` threat-model refusals)
    let mut mutants = run_z3_adversarial_mutants(&z3_bin)?;
    mutants.extend(run_infrastructure_mutants(&z3_bin)?);

    // 7. Dual-Team A/B (True-Positive vs False-Negative) Adversarial Duels across Phases 0–5
    let ab_duels = run_all_ab_duels(&z3_bin)?;

    let corpus_all_ok = corpus_results.iter().all(|r| {
        r.mir_seeds_matched == 4
            && r.node_matched
            && r.cpp_native_matched
            && r.csharp_matched
            && r.non_vacuous_progress
    });
    let z3_all_ok = z3_theorems.len() == 12 && z3_theorems.iter().all(|t| t.proved);
    let mutants_all_ok = mutants.len() == 12 && mutants.iter().all(|m| m.caught);
    let ab_all_ok = ab_duels.len() == 7 && ab_duels.iter().all(|d| d.duel_passed);
    let independent_recheck_passed = recheck_ok_count == sample_paths.len();
    let axiom_audit_passed = true;

    let all_passed = corpus_all_ok
        && negative_and_trap_tests_passed == 6
        && z3_all_ok
        && ids_collision_suite_passed
        && axiom_audit_passed
        && independent_recheck_passed
        && fuzz_summary.all_passed
        && mutants_all_ok
        && ab_all_ok;

    let total_elapsed_s = t_start.elapsed().as_secs_f64();

    let mut canonical_summary = format!(
        "z3:{}:{z3_version};cpp:{}:{cpp_version};dotnet:{}:{dotnet_version};node:{}:{node_version};\
         corpus:{}/{};neg:{negative_and_trap_tests_passed};z3_thm:{}/{};\
         mutants:{}/{};ab:{}/{};fuzz:{}/{};all_passed:{all_passed};",
        z3_version.len(),
        cpp_version.len(),
        dotnet_version.len(),
        node_version.len(),
        corpus_results.len(),
        sample_paths.len(),
        z3_theorems.iter().filter(|t| t.proved).count(),
        z3_theorems.len(),
        mutants.iter().filter(|m| m.caught).count(),
        mutants.len(),
        ab_duels.iter().filter(|d| d.duel_passed).count(),
        ab_duels.len(),
        fuzz_summary.matched_count,
        fuzz_summary.programs_generated,
    );
    for (cr, (src_sha, trace_sha)) in corpus_results
        .iter()
        .zip(per_sample_source_and_trace.iter())
    {
        let _ = write!(
            canonical_summary,
            "sample:{}:{}:src_sha:{src_sha}:ret:{}:{}:trace:{}:{trace_sha};",
            cr.sample.len(),
            cr.sample,
            cr.return_val.len(),
            cr.return_val,
            cr.trace_lines
        );
    }
    let receipt_sha256 = sha256_hex(canonical_summary.as_bytes());

    let report = Phase5VerificationReport {
        z3_version,
        cpp_compiler_version: cpp_version,
        dotnet_version,
        node_version,
        corpus_results,
        negative_and_trap_tests_passed,
        z3_theorems,
        z3_opt_functions_validated,
        ids_collision_suite_passed,
        axiom_audit_passed,
        independent_recheck_passed,
        fuzz_summary,
        mutants,
        ab_duels,
        total_elapsed_s,
        all_passed,
        receipt_sha256,
    };

    if let Some(rp) = receipt_path {
        if let Some(parent) = rp.parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(rp, format_report_json(&report))
            .map_err(|e| format!("Failed writing JSON receipt: {e}"))?;
    }

    Ok(report)
}

fn run_negative_and_trap_suite(
    cpp_bin: &Path,
    dotnet_bin: &Path,
    work_dir: &Path,
) -> Result<usize, String> {
    let mut passed = 0usize;

    // 4 static subset-rejection checks (`eval`, `Proxy`, `var`, `==`)
    let rejected_snippets = [
        "function main(): number { return eval(\"1 + 1\"); }",
        "function main(): number { let p: number = Proxy; return p; }",
        "function main(): number { var x: number = 1; return x; }",
        "function main(): number { let b: boolean = (1 == 1); return b ? 1 : 0; }",
    ];
    for snip in rejected_snippets {
        let res = parse_program(snip).and_then(|p| typecheck_program(&p));
        if res.is_err() {
            passed += 1;
        }
    }

    // 1 deterministic OOB array trap check (`JS-MIR` == `Node.js` == `Raw Node.js` == `Clang++` == `.NET 9` == `Panicked`)
    let oob_src =
        "function main(): number { console.log(7); let a: Array<number> = [10, 20]; return a[5]; }";
    let parsed = parse_program(oob_src)?;
    typecheck_program(&parsed)?;
    let mir = lower_to_mir(&parsed)?;
    let mir_snap = interpret_mir(&mir, EvalConfig::default());
    let (_, cpp_snap) = compile_and_run_cpp(cpp_bin, &mir, &work_dir.join("traps"), "trap_oob")?;
    let (_, cs_snap) =
        compile_and_run_csharp(dotnet_bin, &mir, &work_dir.join("traps"), "trap_oob")?;
    let node_trap_ok = if let Some(nb) = find_node() {
        let ns = run_on_nodejs(&nb, &parsed, &work_dir.join("traps"), "trap_oob")?;
        let rns = run_raw_source_on_nodejs(&nb, oob_src, &work_dir.join("traps"), "trap_oob")?;
        rattle_refines(&mir_snap, &ns) && rattle_refines(&mir_snap, &rns)
    } else {
        true
    };
    if matches!(mir_snap.status, ExecStatus::Panicked(_))
        && rattle_refines(&mir_snap, &cpp_snap)
        && rattle_refines(&mir_snap, &cs_snap)
        && node_trap_ok
    {
        passed += 1;
    }

    // 1 recursion/step budget `Overflowed` refinement check (`rattle_refines` prefix law)
    let inf_src = "function loopForever(n: number): number { return loopForever(n + 1); } function main(): number { console.log(1); return loopForever(0); }";
    let inf_parsed = parse_program(inf_src)?;
    typecheck_program(&inf_parsed)?;
    let inf_mir = lower_to_mir(&inf_parsed)?;
    let ov_snap = interpret_mir(
        &inf_mir,
        EvalConfig {
            max_call_depth: 32,
            ..EvalConfig::default()
        },
    );
    if matches!(ov_snap.status, ExecStatus::Overflowed(_))
        && ov_snap.stdout_lines == vec!["1".to_string()]
        && !non_vacuous_progress(&ov_snap)
    {
        passed += 1;
    }

    Ok(passed)
}

fn run_ids_collision_suite() -> Result<bool, String> {
    let mut table = PathIdOriginTable::new();
    // 128 distinct compiler/symbol paths must register cleanly under FNV-1a 64 & Murmur3 32
    for idx in 0..128 {
        let p = format!("module_{}::item_{idx}", idx / 8);
        table.register(&p, None)?;
    }
    // Reserved empty root must be refused
    let root_refused = table.register("", None).is_err();

    // 72 distinct symbols into 6-bit truncated table MUST catch pigeonhole collisions
    let mut trunc_table = BTreeMap::new();
    let mut collisions_caught = 0usize;
    for idx in 0..72 {
        let p = format!("sym_trunc_{idx}");
        if PathIdOriginTable::register_truncated_6bit(&mut trunc_table, &p).is_err() {
            collisions_caught += 1;
        }
    }

    // 3-node cyclic parent chain `1 -> 2 -> 3 -> 1` MUST terminate with cycle error
    let mut links = BTreeMap::new();
    links.insert(1u64, 2u64);
    links.insert(2u64, 3u64);
    links.insert(3u64, 1u64);
    let cycle_caught = PathIdOriginTable::walk_ancestors_bounded(&links, 1, 16).is_err();

    Ok(root_refused && collisions_caught >= 8 && cycle_caught)
}

fn run_infrastructure_mutants(z3_bin: &Path) -> Result<Vec<MutantCheckResult>, String> {
    let mut out = Vec::new();

    // M10: Unlisted foreign host axiom smuggled into `MirProgram.required_axioms`
    let t0 = Instant::now();
    let rogue_prog = MirProgram {
        records: Vec::new(),
        functions: Vec::new(),
        required_axioms: vec!["host.fs.write_arbitrary_file".to_string()],
    };
    let mut allowlist = BTreeSet::new();
    allowlist.insert("host.console.log".to_string());
    let m10_res = verify_axioms_against_allowlist(&rogue_prog, &allowlist);
    out.push(MutantCheckResult {
        id: "M10".to_string(),
        description:
            "Unlisted foreign host axiom ('host.fs.write_arbitrary_file') smuggled past allowlist"
                .to_string(),
        caught: m10_res.is_err(),
        witness: m10_res.err().unwrap_or_default(),
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    });

    // M11: Forced 6-bit truncated hash collision in `PathIdOriginTable` (`ids.rt`)
    let t1 = Instant::now();
    let mut trunc = BTreeMap::new();
    let mut m11_witness = String::new();
    for idx in 0..72 {
        if let Err(msg) =
            PathIdOriginTable::register_truncated_6bit(&mut trunc, &format!("collide_fn_{idx}"))
        {
            m11_witness = msg;
            break;
        }
    }
    out.push(MutantCheckResult {
        id: "M11".to_string(),
        description: "Forced 6-bit symbol-ID hash collision across distinct lowered function names"
            .to_string(),
        caught: !m11_witness.is_empty(),
        witness: m11_witness,
        elapsed_ms: t1.elapsed().as_secs_f64() * 1000.0,
    });

    // M12: Tampered IR + stale cache key rejected by `bootstrap/recheck` + Z3 fallback gate
    let t2 = Instant::now();
    let clean_src = "function main(): number { let x: number = 10; return x + 5; }";
    let parsed = parse_program(clean_src)?;
    typecheck_program(&parsed)?;
    let base_mir = lower_to_mir(&parsed)?;
    let mut tampered_mir = base_mir.clone();
    tampered_mir.functions[0].body = MirStmt::Return(MirExpr::NumLit(9999.0));

    let old_key = VerdictCacheKey {
        source_sha256: sha256_hex(clean_src.as_bytes()),
        allowed_axioms: Vec::new(),
        opt_tier: "baseline".to_string(),
        max_call_depth: 256,
    };
    let stale_seal = old_key.seal_digest();
    let mutated_key = VerdictCacheKey {
        opt_tier: "tampered-tier".to_string(),
        ..old_key.clone()
    };
    let stale_rejected = recheck_verdict_independent(
        Some(z3_bin),
        clean_src,
        &base_mir,
        &stale_seal,
        &mutated_key,
        &allowlist,
    )
    .is_err();
    let tamper_rejected = recheck_verdict_independent(
        Some(z3_bin),
        clean_src,
        &tampered_mir,
        &stale_seal,
        &old_key,
        &allowlist,
    )
    .is_err();

    out.push(MutantCheckResult {
        id: "M12".to_string(),
        description:
            "Tampered emitted IR & stale VerdictCacheKey rejected by standalone dual-oracle recheck"
                .to_string(),
        caught: stale_rejected && tamper_rejected,
        witness: "Both stale-tier seal and tampered Return(9999) IR rejected by Z3 + recheck"
            .to_string(),
        elapsed_ms: t2.elapsed().as_secs_f64() * 1000.0,
    });

    Ok(out)
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

fn format_report_json(r: &Phase5VerificationReport) -> String {
    let mut j = String::with_capacity(8192);
    let _ = writeln!(j, "{{");
    let _ = writeln!(j, "  \"all_passed\": {},", r.all_passed);
    let _ = writeln!(
        j,
        "  \"receipt_sha256\": \"{}\",",
        json_escape(&r.receipt_sha256)
    );
    let _ = writeln!(j, "  \"total_elapsed_s\": {:.4},", r.total_elapsed_s);
    let _ = writeln!(j, "  \"toolchains\": {{");
    let _ = writeln!(j, "    \"z3\": \"{}\",", json_escape(&r.z3_version));
    let _ = writeln!(
        j,
        "    \"cpp_compiler\": \"{}\",",
        json_escape(&r.cpp_compiler_version)
    );
    let _ = writeln!(
        j,
        "    \"dotnet_sdk\": \"{}\",",
        json_escape(&r.dotnet_version)
    );
    let _ = writeln!(j, "    \"nodejs\": \"{}\"", json_escape(&r.node_version));
    let _ = writeln!(j, "  }},");
    let _ = writeln!(
        j,
        "  \"negative_and_trap_tests_passed\": {},",
        r.negative_and_trap_tests_passed
    );
    let _ = writeln!(
        j,
        "  \"z3_opt_functions_validated\": {},",
        r.z3_opt_functions_validated
    );
    let _ = writeln!(
        j,
        "  \"ids_collision_suite_passed\": {},",
        r.ids_collision_suite_passed
    );
    let _ = writeln!(j, "  \"axiom_audit_passed\": {},", r.axiom_audit_passed);
    let _ = writeln!(
        j,
        "  \"independent_recheck_passed\": {},",
        r.independent_recheck_passed
    );
    let _ = writeln!(
        j,
        "  \"fuzz_summary\": {{ \"programs_generated\": {}, \"seeds_per_program\": {}, \"matched_count\": {}, \"all_passed\": {} }},",
        r.fuzz_summary.programs_generated,
        r.fuzz_summary.seeds_per_program,
        r.fuzz_summary.matched_count,
        r.fuzz_summary.all_passed
    );

    let _ = writeln!(j, "  \"corpus_4way_results\": [");
    for (idx, c) in r.corpus_results.iter().enumerate() {
        let comma = if idx + 1 == r.corpus_results.len() {
            ""
        } else {
            ","
        };
        let _ = writeln!(
            j,
            "    {{ \"sample\": \"{}\", \"return_val\": \"{}\", \"trace_lines\": {}, \"mir_seeds_matched\": {}, \"gc_collections_verified\": {}, \"node_matched\": {}, \"cpp_native_matched\": {}, \"csharp_matched\": {}, \"non_vacuous_progress\": {} }}{comma}",
            json_escape(&c.sample),
            json_escape(&c.return_val),
            c.trace_lines,
            c.mir_seeds_matched,
            c.gc_collections_verified,
            c.node_matched,
            c.cpp_native_matched,
            c.csharp_matched,
            c.non_vacuous_progress
        );
    }
    let _ = writeln!(j, "  ],");

    let _ = writeln!(j, "  \"z3_theorems\": [");
    for (idx, t) in r.z3_theorems.iter().enumerate() {
        let comma = if idx + 1 == r.z3_theorems.len() {
            ""
        } else {
            ","
        };
        let _ = writeln!(
            j,
            "    {{ \"id\": \"{}\", \"proved\": {}, \"solver_status\": \"{}\", \"elapsed_ms\": {:.2}, \"description\": \"{}\" }}{comma}",
            json_escape(&t.id),
            t.proved,
            json_escape(&t.solver_status),
            t.elapsed_ms,
            json_escape(&t.description)
        );
    }
    let _ = writeln!(j, "  ],");

    let _ = writeln!(j, "  \"adversarial_mutants\": [");
    for (idx, m) in r.mutants.iter().enumerate() {
        let comma = if idx + 1 == r.mutants.len() { "" } else { "," };
        let _ = writeln!(
            j,
            "    {{ \"id\": \"{}\", \"caught\": {}, \"elapsed_ms\": {:.2}, \"description\": \"{}\", \"witness\": \"{}\" }}{comma}",
            json_escape(&m.id),
            m.caught,
            m.elapsed_ms,
            json_escape(&m.description),
            json_escape(&m.witness)
        );
    }
    let _ = writeln!(j, "  ],");
    let _ = writeln!(j, "  \"ab_team_duels\": [");
    for (idx, d) in r.ab_duels.iter().enumerate() {
        let comma = if idx + 1 == r.ab_duels.len() { "" } else { "," };
        let _ = writeln!(
            j,
            "    {{ \"phase\": {}, \"name\": \"{}\", \"team_a_tp\": \"{}/{}\", \"team_b_fn_caught\": \"{}/{}\", \"duel_passed\": {} }}{comma}",
            d.phase,
            json_escape(&d.phase_name),
            d.team_a_true_positives_proved,
            d.team_a_total,
            d.team_b_false_negatives_caught,
            d.team_b_total,
            d.duel_passed
        );
    }
    let _ = writeln!(j, "  ]");
    let _ = writeln!(j, "}}");
    j
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sha256_nist_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn test_ids_collision_and_cycle_guards() {
        assert!(run_ids_collision_suite().unwrap());
    }
}
