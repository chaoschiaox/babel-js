#![forbid(unsafe_code)]
//! Zero-Shared-Code `Rattle`-Methodology Verifier Kernel for `JS <=> C++20 / C# 13`
//! Byte-Identical Round-Trip Conversion (`babel_js_roundtrip_verify`).
//!
//! Enforces `AnTT`'s `Door::exchange` (`antt/docs/kernel/wire.md`) and `Rattle`'s `lemmas_test`
//! DAG firewall at the Cargo crate level: this crate has **zero** dependencies on
//! `verified_js_compiler`, so its validators cannot share ASTs, lexers, or helpers with the
//! compiler or decompiler under test.

pub mod codecs;
pub mod invisible;
pub mod net_outline;
pub mod smt_meta;

use crate::invisible::{
    audit_invisible_characters_for_lang, classify_source_bytes_for_lang, InvisibleAuditOutcome,
    SourceLang,
};
use crate::net_outline::{
    split_and_parse_footer, verify_compact_payload_and_seal,
    verify_declared_axioms_against_live_code, verify_no_rogue_preprocessor_or_splice,
    verify_outline_and_coverage_floor, verify_strict_dyck_balance,
    verify_target_origin_declared_axioms, verify_target_origin_outline_floor,
    IndependentOutlineCensus,
};

/// Individual single-check verifier faults (`VF01`..`VF12`) modeled on
/// `/Users/matthew/Documents/GitHub/rattle/antt/tools/statement-faults` (`ANTT_STATEMENT_FAULTS`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum VerifierFault {
    /// Skips `orig_js == recovered_from_cpp` byte-identity check.
    VF01DisableCppByteIdentityCheck,
    /// Skips `orig_js == recovered_from_cs` byte-identity check.
    VF02DisableCsharpByteIdentityCheck,
    /// Skips `invisible-characters` Trojan-Source / bidi / zero-width gate.
    VF03DisableInvisibleCharactersGate,
    /// Skips strict `{ } ( ) [ ]` Dyck pushdown balance check.
    VF04DisableStrictDyckCheck,
    /// Skips independent JS function/record -> `fn_*`/`Rec_*` coverage floor.
    VF05DisableOutlineAndCoverageFloor,
    /// Skips `compact.rt` `0xFF + <255` canonical varint check.
    VF06DisableCanonicalCompactVarintCheck,
    /// Skips `reemitted_live_body == actual_live_body` shadow-desync tamper lock.
    VF07DisableLiveBodyReemitLock,
    /// Skips `RoundtripSealInputs` SHA-256 seal check.
    VF08DisableVerdictSealCheck,
    /// Skips `paste-back` re-emission & cross-target diamond check.
    VF09DisablePasteBackCrossTargetCheck,
    /// Skips LF/CRLF & UTF-8 BOM mode parity check.
    VF10DisableEolAndBomPreservationCheck,
    /// Skips `ids.rt` `ClaimsOriginTable` collision & reserved-root refusal.
    VF11DisableItemIdCollisionRefusal,
    /// Skips Gate `Q2` per-branch Z3 `SAT` non-vacuity check.
    VF12DisableZ3PerBranchSatGate,
}

impl VerifierFault {
    /// Complete ordered table of all 12 plantable verifier faults.
    pub const ALL: &[VerifierFault] = &[
        Self::VF01DisableCppByteIdentityCheck,
        Self::VF02DisableCsharpByteIdentityCheck,
        Self::VF03DisableInvisibleCharactersGate,
        Self::VF04DisableStrictDyckCheck,
        Self::VF05DisableOutlineAndCoverageFloor,
        Self::VF06DisableCanonicalCompactVarintCheck,
        Self::VF07DisableLiveBodyReemitLock,
        Self::VF08DisableVerdictSealCheck,
        Self::VF09DisablePasteBackCrossTargetCheck,
        Self::VF10DisableEolAndBomPreservationCheck,
        Self::VF11DisableItemIdCollisionRefusal,
        Self::VF12DisableZ3PerBranchSatGate,
    ];

    /// Short fault code (`"VF_01"`..`"VF_12"`).
    pub fn code(&self) -> &'static str {
        match self {
            Self::VF01DisableCppByteIdentityCheck => "VF_01",
            Self::VF02DisableCsharpByteIdentityCheck => "VF_02",
            Self::VF03DisableInvisibleCharactersGate => "VF_03",
            Self::VF04DisableStrictDyckCheck => "VF_04",
            Self::VF05DisableOutlineAndCoverageFloor => "VF_05",
            Self::VF06DisableCanonicalCompactVarintCheck => "VF_06",
            Self::VF07DisableLiveBodyReemitLock => "VF_07",
            Self::VF08DisableVerdictSealCheck => "VF_08",
            Self::VF09DisablePasteBackCrossTargetCheck => "VF_09",
            Self::VF10DisableEolAndBomPreservationCheck => "VF_10",
            Self::VF11DisableItemIdCollisionRefusal => "VF_11",
            Self::VF12DisableZ3PerBranchSatGate => "VF_12",
        }
    }
}

/// Complete round-trip unit bundle passed across the `VerifierDoor` wire boundary.
#[derive(Clone, Copy, Debug)]
pub struct RoundtripUnitInput<'a> {
    /// Relative file path (`"01_arithmetic_fold.js"`).
    pub rel_path: &'a str,
    /// Exact original JS bytes.
    pub orig_js: &'a [u8],
    /// Emitted round-trip C++20 source text (live C++20 body + `compact.rt` footer).
    pub emitted_cpp: &'a str,
    /// Emitted round-trip C# 13 source text (live C# 13 body + `compact.rt` footer).
    pub emitted_cs: &'a str,
    /// JS bytes recovered from `emitted_cpp` by the C++20 reverse pipeline.
    pub recovered_js_from_cpp: &'a [u8],
    /// JS bytes recovered from `emitted_cs` by the C# 13 reverse pipeline.
    pub recovered_js_from_cs: &'a [u8],
    /// Live C++20 body freshly re-emitted from `recovered_js_from_cpp`.
    pub reemitted_cpp_live_body: &'a str,
    /// Live C# 13 body freshly re-emitted from `recovered_js_from_cs`.
    pub reemitted_cs_live_body: &'a str,
    /// Full C++20 artifact re-emitted after cross-target `JS -> C# 13 -> JS -> C++20` trip.
    pub cross_target_cpp_from_cs: &'a str,
}

/// Verified round-trip unit verdict returned by `VerifierDoor`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RoundtripUnitVerdict {
    /// Invisible-character audit outcome on `orig_js`.
    pub invisible: InvisibleAuditOutcome,
    /// Independent C++20 outline & `compact.rt` census.
    pub cpp_census: IndependentOutlineCensus,
    /// Independent C# 13 outline & `compact.rt` census.
    pub cs_census: IndependentOutlineCensus,
}

/// Isolated `Door::exchange` verifier entrypoint (`0` shared code with `verified_js_compiler`).
pub struct VerifierDoor;

impl VerifierDoor {
    /// Verify a complete `JS -> (C++20, C# 13) -> JS` round-trip unit bundle across `CV-1`..`CV-5`.
    pub fn verify_roundtrip_bundle(
        input: &RoundtripUnitInput<'_>,
        fault: Option<VerifierFault>,
    ) -> Result<RoundtripUnitVerdict, String> {
        let orig_js_str = std::str::from_utf8(input.orig_js)
            .map_err(|_| format!("InvalidUtf8Js in '{}'", input.rel_path))?;

        let js_roles = classify_source_bytes_for_lang(orig_js_str, SourceLang::Js);
        let cpp_roles = classify_source_bytes_for_lang(input.emitted_cpp, SourceLang::Cpp20);
        let cs_roles = classify_source_bytes_for_lang(input.emitted_cs, SourceLang::CSharp13);

        // 1. CV-1: `invisible-characters` gate on JS, C++20, and C# 13
        let skip_inv = fault == Some(VerifierFault::VF03DisableInvisibleCharactersGate);
        let inv_js = invisible::audit_invisible_characters_for_lang(
            input.rel_path,
            orig_js_str,
            &js_roles,
            SourceLang::Js,
            skip_inv,
        );
        if let Some(v) = inv_js.violations.first() {
            return Err(format!("InvisibleViolation(js): {}", v.detail));
        }
        let inv_cpp = audit_invisible_characters_for_lang(
            "emitted_cpp",
            input.emitted_cpp,
            &cpp_roles,
            SourceLang::Cpp20,
            skip_inv,
        );
        if let Some(v) = inv_cpp.violations.first() {
            return Err(format!("InvisibleViolation(cpp): {}", v.detail));
        }
        let inv_cs = audit_invisible_characters_for_lang(
            "emitted_cs",
            input.emitted_cs,
            &cs_roles,
            SourceLang::CSharp13,
            skip_inv,
        );
        if let Some(v) = inv_cs.violations.first() {
            return Err(format!("InvisibleViolation(cs): {}", v.detail));
        }

        // 2. Split & validate round-trip footers
        let cpp_env = split_and_parse_footer(input.emitted_cpp)?;
        let cs_env = split_and_parse_footer(input.emitted_cs)?;

        // 3. Strict pushdown Dyck balance on `orig_js`, `cpp_live_body`, and `cs_live_body`
        let skip_dyck = fault == Some(VerifierFault::VF04DisableStrictDyckCheck);
        verify_strict_dyck_balance(input.rel_path, orig_js_str, &js_roles, skip_dyck)?;
        let cpp_live_roles = classify_source_bytes_for_lang(&cpp_env.live_body, SourceLang::Cpp20);
        let cs_live_roles = classify_source_bytes_for_lang(&cs_env.live_body, SourceLang::CSharp13);
        verify_strict_dyck_balance("cpp_live", &cpp_env.live_body, &cpp_live_roles, skip_dyck)?;
        verify_strict_dyck_balance("cs_live", &cs_env.live_body, &cs_live_roles, skip_dyck)?;

        // 4. Independent `"The Net"` outline & NonVacuousProgress coverage floor
        let skip_cov = fault == Some(VerifierFault::VF05DisableOutlineAndCoverageFloor);
        let (fn_cnt, rec_cnt) = verify_outline_and_coverage_floor(
            orig_js_str,
            &js_roles,
            &cpp_env.live_body,
            &cs_env.live_body,
            skip_cov,
        )?;

        // 5. Independent `compact.rt` binary payload & `RoundtripSealInputs` SHA-256 audit
        let skip_varint = fault == Some(VerifierFault::VF06DisableCanonicalCompactVarintCheck);
        let skip_seal = fault == Some(VerifierFault::VF08DisableVerdictSealCheck);
        let skip_eol = fault == Some(VerifierFault::VF10DisableEolAndBomPreservationCheck);
        let mut cpp_census = verify_compact_payload_and_seal(
            input.orig_js,
            &cpp_env,
            "cpp20",
            skip_varint,
            skip_seal,
            skip_eol,
        )?;
        let mut cs_census = verify_compact_payload_and_seal(
            input.orig_js,
            &cs_env,
            "csharp13",
            skip_varint,
            skip_seal,
            skip_eol,
        )?;
        cpp_census.js_functions = fn_cnt;
        cpp_census.js_record_aliases = rec_cnt;
        cs_census.js_functions = fn_cnt;
        cs_census.js_record_aliases = rec_cnt;
        if !skip_seal {
            if cpp_env.opt_tier != cs_env.opt_tier {
                return Err(format!(
                    "CrossTargetOptTierMismatch in '{}': cpp='{}' != cs='{}'",
                    input.rel_path, cpp_env.opt_tier, cs_env.opt_tier
                ));
            }
            if !skip_cov {
                verify_declared_axioms_against_live_code(
                    orig_js_str,
                    &cpp_env.live_body,
                    &cs_env.live_body,
                    &cpp_census.declared_axioms,
                    &cs_census.declared_axioms,
                )?;
            }
        }

        // 6. Live-body re-emission lock (defeats shadow-comment desync / live code tampering!)
        if fault != Some(VerifierFault::VF07DisableLiveBodyReemitLock) {
            if cpp_env.live_body != input.reemitted_cpp_live_body {
                return Err(format!(
                    "LiveCppBodyDesync in '{}': live C++20 code differs from re-emitted JS AST",
                    input.rel_path
                ));
            }
            if cs_env.live_body != input.reemitted_cs_live_body {
                return Err(format!(
                    "LiveCsharpBodyDesync in '{}': live C# 13 code differs from re-emitted JS AST",
                    input.rel_path
                ));
            }
        }

        // 7. Exact byte-for-byte identity checks (`JS -> C++20 -> JS` and `JS -> C# 13 -> JS`)
        if fault != Some(VerifierFault::VF01DisableCppByteIdentityCheck)
            && input.orig_js != input.recovered_js_from_cpp
        {
            return Err(format!(
                "CppRoundtripByteDrift in '{}': orig={} bytes vs recovered={} bytes",
                input.rel_path,
                input.orig_js.len(),
                input.recovered_js_from_cpp.len()
            ));
        }
        if fault != Some(VerifierFault::VF02DisableCsharpByteIdentityCheck)
            && input.orig_js != input.recovered_js_from_cs
        {
            return Err(format!(
                "CsharpRoundtripByteDrift in '{}': orig={} bytes vs recovered={} bytes",
                input.rel_path,
                input.orig_js.len(),
                input.recovered_js_from_cs.len()
            ));
        }

        // 8. `paste-back` cross-target commuting diamond (`emit_cpp(rev_cs(emit_cs(js))) == emit_cpp(js)`)
        if fault != Some(VerifierFault::VF09DisablePasteBackCrossTargetCheck)
            && input.cross_target_cpp_from_cs != input.emitted_cpp
        {
            return Err(format!(
                "PasteBackCrossTargetDrift in '{}': JS->C#->JS->C++ differs from JS->C++",
                input.rel_path
            ));
        }

        Ok(RoundtripUnitVerdict {
            invisible: inv_js,
            cpp_census,
            cs_census,
        })
    }

    /// Independently verify a symmetric target-origin (`C++20 -> JS -> C++20` AND `C# 13 -> JS -> C# 13`)
    /// byte-identical source round-trip bundle with zero shared code (`[u8] == [u8]` hard gate!).
    pub fn verify_target_origin_roundtrip_pair(
        input: &TargetOriginRoundtripPairInput<'_>,
        fault: Option<VerifierFault>,
    ) -> Result<RoundtripUnitVerdict, String> {
        let orig_cpp_str = std::str::from_utf8(input.orig_cpp)
            .map_err(|_| format!("InvalidUtf8OrigCpp in '{}'", input.rel_path))?;
        let orig_cs_str = std::str::from_utf8(input.orig_cs)
            .map_err(|_| format!("InvalidUtf8OrigCsharp in '{}'", input.rel_path))?;

        let cpp_roles = classify_source_bytes_for_lang(orig_cpp_str, SourceLang::Cpp20);
        let cs_roles = classify_source_bytes_for_lang(orig_cs_str, SourceLang::CSharp13);
        let js_cpp_roles =
            classify_source_bytes_for_lang(input.emitted_js_from_cpp, SourceLang::Js);
        let js_cs_roles = classify_source_bytes_for_lang(input.emitted_js_from_cs, SourceLang::Js);

        // 1. CV-1: `invisible-characters` gate on C++20, C# 13, and both emitted JS files
        let skip_inv = fault == Some(VerifierFault::VF03DisableInvisibleCharactersGate);
        let inv_cpp = audit_invisible_characters_for_lang(
            "orig_cpp",
            orig_cpp_str,
            &cpp_roles,
            SourceLang::Cpp20,
            skip_inv,
        );
        if let Some(v) = inv_cpp.violations.first() {
            return Err(format!(
                "TargetOriginInvisibleViolation(orig_cpp): {}",
                v.detail
            ));
        }
        for (lbl, txt, roles, slang) in [
            ("orig_cs", orig_cs_str, &cs_roles[..], SourceLang::CSharp13),
            (
                "js_from_cpp",
                input.emitted_js_from_cpp,
                &js_cpp_roles[..],
                SourceLang::Js,
            ),
            (
                "js_from_cs",
                input.emitted_js_from_cs,
                &js_cs_roles[..],
                SourceLang::Js,
            ),
        ] {
            let rep =
                invisible::audit_invisible_characters_for_lang(lbl, txt, roles, slang, skip_inv);
            if let Some(v) = rep.violations.first() {
                return Err(format!(
                    "TargetOriginInvisibleViolation({lbl}): {}",
                    v.detail
                ));
            }
        }

        // 2. Split & validate `origin-cpp20` (`BJC1`) and `origin-csharp13` (`BJN1`) JS footers
        let js_cpp_env = split_and_parse_footer(input.emitted_js_from_cpp)?;
        let js_cs_env = split_and_parse_footer(input.emitted_js_from_cs)?;

        // 3. Strict pushdown Dyck balance on `orig_cpp`, `orig_cs`, and both live JS bodies
        let skip_dyck = fault == Some(VerifierFault::VF04DisableStrictDyckCheck);
        verify_strict_dyck_balance("orig_cpp", orig_cpp_str, &cpp_roles, skip_dyck)?;
        verify_strict_dyck_balance("orig_cs", orig_cs_str, &cs_roles, skip_dyck)?;
        let js_cpp_live_roles =
            classify_source_bytes_for_lang(&js_cpp_env.live_body, SourceLang::Js);
        let js_cs_live_roles = classify_source_bytes_for_lang(&js_cs_env.live_body, SourceLang::Js);
        verify_strict_dyck_balance(
            "js_from_cpp_live",
            &js_cpp_env.live_body,
            &js_cpp_live_roles,
            skip_dyck,
        )?;
        verify_strict_dyck_balance(
            "js_from_cs_live",
            &js_cs_env.live_body,
            &js_cs_live_roles,
            skip_dyck,
        )?;

        // 4. Independent `"The Net"` outline & NonVacuousProgress coverage floor
        let skip_cov = fault == Some(VerifierFault::VF05DisableOutlineAndCoverageFloor);
        if !skip_cov {
            verify_no_rogue_preprocessor_or_splice(orig_cpp_str, &cpp_roles, SourceLang::Cpp20)?;
            verify_no_rogue_preprocessor_or_splice(orig_cs_str, &cs_roles, SourceLang::CSharp13)?;
        }
        let (fn_cnt_cpp, rec_cnt_cpp) = verify_target_origin_outline_floor(
            &js_cpp_env.live_body,
            &js_cpp_live_roles,
            orig_cpp_str,
            orig_cs_str,
            skip_cov,
        )?;
        let (fn_cnt_cs, rec_cnt_cs) = verify_target_origin_outline_floor(
            &js_cs_env.live_body,
            &js_cs_live_roles,
            orig_cpp_str,
            orig_cs_str,
            skip_cov,
        )?;

        // 5. Independent `BJC1` / `BJN1` `compact.rt` binary payload & V2 `RoundtripSealInputs` SHA-256 audit
        let skip_varint = fault == Some(VerifierFault::VF06DisableCanonicalCompactVarintCheck);
        let skip_seal = fault == Some(VerifierFault::VF08DisableVerdictSealCheck);
        let skip_eol = fault == Some(VerifierFault::VF10DisableEolAndBomPreservationCheck);
        let mut cpp_census = verify_compact_payload_and_seal(
            input.orig_cpp,
            &js_cpp_env,
            "origin-cpp20",
            skip_varint,
            skip_seal,
            skip_eol,
        )?;
        let mut cs_census = verify_compact_payload_and_seal(
            input.orig_cs,
            &js_cs_env,
            "origin-csharp13",
            skip_varint,
            skip_seal,
            skip_eol,
        )?;
        cpp_census.js_functions = fn_cnt_cpp;
        cpp_census.js_record_aliases = rec_cnt_cpp;
        cs_census.js_functions = fn_cnt_cs;
        cs_census.js_record_aliases = rec_cnt_cs;
        if !skip_seal && !skip_cov {
            verify_target_origin_declared_axioms(
                orig_cpp_str,
                orig_cs_str,
                &js_cpp_env.live_body,
                &js_cs_env.live_body,
                &cpp_census.declared_axioms,
                &cs_census.declared_axioms,
            )?;
        }

        // 6. Live-JS body re-decompilation lock (defeats shadow-comment desync / live JS tampering!)
        if fault != Some(VerifierFault::VF07DisableLiveBodyReemitLock) {
            if js_cpp_env.live_body != input.reemitted_js_from_cpp_live_body {
                return Err(format!(
                    "LiveJsFromCppBodyDesync in '{}': live JS differs from re-decompiled C++20",
                    input.rel_path
                ));
            }
            if js_cs_env.live_body != input.reemitted_js_from_cs_live_body {
                return Err(format!(
                    "LiveJsFromCsharpBodyDesync in '{}': live JS differs from re-decompiled C# 13",
                    input.rel_path
                ));
            }
        }

        // 7. HARD BYTE-FOR-BYTE SOURCE IDENTITY GATE (`C++20 -> JS -> C++20` & `C# 13 -> JS -> C# 13`)
        if fault != Some(VerifierFault::VF01DisableCppByteIdentityCheck)
            && input.orig_cpp != input.recovered_cpp_from_js
        {
            return Err(format!(
                "CppOriginRoundtripByteDrift in '{}': orig_cpp={} bytes vs recovered_cpp={} bytes",
                input.rel_path,
                input.orig_cpp.len(),
                input.recovered_cpp_from_js.len()
            ));
        }
        if fault != Some(VerifierFault::VF02DisableCsharpByteIdentityCheck)
            && input.orig_cs != input.recovered_cs_from_js
        {
            return Err(format!(
                "CsharpOriginRoundtripByteDrift in '{}': orig_cs={} bytes vs recovered_cs={} bytes",
                input.rel_path,
                input.orig_cs.len(),
                input.recovered_cs_from_js.len()
            ));
        }

        // 8. Cross-target live-JS convergence (`C++20 -> JS` live body == `C# 13 -> JS` live body when paired)
        if fault != Some(VerifierFault::VF09DisablePasteBackCrossTargetCheck)
            && js_cpp_env.live_body != js_cs_env.live_body
        {
            return Err(format!(
                "TargetOriginLiveJsDivergence in '{}': C++20->JS live body differs from C#13->JS live body",
                input.rel_path
            ));
        }

        Ok(RoundtripUnitVerdict {
            invisible: inv_cpp,
            cpp_census,
            cs_census,
        })
    }
}

/// Complete target-origin (`C++20 -> JS -> C++20` & `C# 13 -> JS -> C# 13`) round-trip pair bundle
/// passed across the `VerifierDoor` wire boundary.
#[derive(Clone, Copy, Debug)]
pub struct TargetOriginRoundtripPairInput<'a> {
    /// Unit label (`"01_arithmetic_fold"`).
    pub rel_path: &'a str,
    /// Exact original C++20 source bytes (`[u8]`).
    pub orig_cpp: &'a [u8],
    /// Exact original C# 13 source bytes (`[u8]`).
    pub orig_cs: &'a [u8],
    /// Coupled round-trip JS artifact emitted from `orig_cpp` (`target=origin-cpp20`).
    pub emitted_js_from_cpp: &'a str,
    /// Coupled round-trip JS artifact emitted from `orig_cs` (`target=origin-csharp13`).
    pub emitted_js_from_cs: &'a str,
    /// C++20 bytes recovered from `emitted_js_from_cpp` (`MUST == orig_cpp` byte-for-byte!).
    pub recovered_cpp_from_js: &'a [u8],
    /// C# 13 bytes recovered from `emitted_js_from_cs` (`MUST == orig_cs` byte-for-byte!).
    pub recovered_cs_from_js: &'a [u8],
    /// Live JS body freshly re-decompiled from `recovered_cpp_from_js`.
    pub reemitted_js_from_cpp_live_body: &'a str,
    /// Live JS body freshly re-decompiled from `recovered_cs_from_js`.
    pub reemitted_js_from_cs_live_body: &'a str,
}
