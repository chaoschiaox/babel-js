//! `AnTT` `"The Net"` Independent Outline, Strict Dyck Pushdown Balance, Footer Wire Audit,
//! and Non-Vacuous Coverage Floor (`RV-RT-2` & `RV-RT-3`).

use std::fmt::Write as _;

use crate::codecs::{
    decode_compact_u32, decode_framed_bytes, hex_decode_strict_lower, sha256_bytes,
    RoundtripSealInputs,
};
use crate::invisible::{classify_source_bytes_for_lang, ByteRole, SourceLang};

/// Prefix of the round-trip metadata footer line.
pub const FOOTER_BEGIN_PREFIX: &str = "// @babel-js-roundtrip-v1 ";
/// Prefix of the SHA-256 seal line.
pub const FOOTER_SEAL_PREFIX: &str = "// @rt-seal: ";
/// Prefix of each hex-armored `compact.rt` payload line.
pub const FOOTER_DATA_PREFIX: &str = "// @rt-data: ";
/// Exact closing sentinel line of the round-trip footer.
pub const FOOTER_END_LINE: &str = "// @babel-js-roundtrip-end";

/// Parsed round-trip footer envelope extracted from a `.cpp` or `.cs` artifact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedFooterEnvelope {
    /// Live executable C++20 or C# 13 source prefix before the footer.
    pub live_body: String,
    /// Target tag (`"cpp20"` or `"csharp13"`).
    pub target_lang: String,
    /// Optimization tier (`"verified-opt"` or `"baseline"`).
    pub opt_tier: String,
    /// Declared 32-byte SHA-256 seal.
    pub seal_bytes: [u8; 32],
    /// Decoded binary `BJR1` `compact.rt` stream.
    pub payload_bytes: Vec<u8>,
}

/// Detect target language from line-anchored footer header or canonical file prologue
/// (never from unanchored substrings inside string literals or comments).
pub fn infer_target_source_lang(src: &str) -> SourceLang {
    for line in src.lines().rev() {
        if let Some(rest) = line.strip_prefix(FOOTER_BEGIN_PREFIX) {
            if rest.split_whitespace().any(|kv| kv == "target=csharp13") {
                return SourceLang::CSharp13;
            }
            if rest.split_whitespace().any(|kv| kv == "target=cpp20") {
                return SourceLang::Cpp20;
            }
            if rest
                .split_whitespace()
                .any(|kv| matches!(kv, "target=origin-cpp20" | "target=origin-csharp13"))
            {
                return SourceLang::Js;
            }
        }
    }
    let body = src.strip_prefix('\u{FEFF}').unwrap_or(src).trim_start();
    if body.starts_with("using System;") {
        SourceLang::CSharp13
    } else {
        SourceLang::Cpp20
    }
}

/// Find every line-anchored `FOOTER_BEGIN_PREFIX` that occurs as an actual top-level comment
/// (never inside a C++20 or C# 13 string literal).
pub fn find_line_anchored_footer_positions(src: &str) -> Vec<usize> {
    find_line_anchored_footer_positions_for_lang(src, infer_target_source_lang(src))
}

/// Language-parameterized line-anchored footer finder.
pub fn find_line_anchored_footer_positions_for_lang(src: &str, lang: SourceLang) -> Vec<usize> {
    let roles = classify_source_bytes_for_lang(src, lang);
    let bytes = src.as_bytes();
    let plen = FOOTER_BEGIN_PREFIX.len();
    let mut positions = Vec::new();
    let mut i = 0usize;
    while i + plen <= bytes.len() {
        let at_line_start = i == 0 || bytes[i - 1] == b'\n';
        if at_line_start
            && roles.get(i).copied() == Some(ByteRole::Comment)
            && &src[i..i + plen] == FOOTER_BEGIN_PREFIX
        {
            positions.push(i);
            i += plen;
        } else {
            i += 1;
        }
    }
    positions
}

/// Split an emitted `.cpp` or `.cs` source text into `(live_body, footer_envelope)`, rejecting
/// missing footers, duplicate footers, duplicate header keys, non-canonical hex chunking, or ANY
/// trailing bytes after `// @babel-js-roundtrip-end\n`.
pub fn split_and_parse_footer(src: &str) -> Result<ParsedFooterEnvelope, String> {
    let footer_positions = find_line_anchored_footer_positions(src);
    let Some(&begin_idx) = footer_positions.first() else {
        return Err("MissingRoundtripFooter: '@babel-js-roundtrip-v1' not found".to_string());
    };
    if footer_positions.len() > 1 {
        return Err("DuplicateRoundtripFooter: multiple footer blocks detected".to_string());
    }
    let live_body = src[..begin_idx].to_string();
    let footer_text = &src[begin_idx..];

    // Enforce strict EOF: footer must end with `// @babel-js-roundtrip-end\n` (no trailing blank lines!)
    if footer_text.contains('\r') {
        return Err("NonCanonicalFooterLineEnding: CR forbidden in footer".to_string());
    }
    let footer_trimmed = footer_text
        .strip_suffix('\n')
        .ok_or_else(|| "MissingTrailingNewlineAfterFooterEnd".to_string())?;

    let mut lines = footer_trimmed.split('\n');
    let header_line = lines
        .next()
        .ok_or_else(|| "EmptyRoundtripFooter".to_string())?;
    let header_kv = header_line
        .strip_prefix(FOOTER_BEGIN_PREFIX)
        .ok_or_else(|| "MalformedRoundtripHeader".to_string())?;

    let mut target_lang = None;
    let mut opt_tier = None;
    for part in header_kv.split_whitespace() {
        if let Some(v) = part.strip_prefix("target=") {
            if target_lang.is_some() {
                return Err("DuplicateHeaderAttr: 'target='".to_string());
            }
            target_lang = Some(v.to_string());
        } else if let Some(v) = part.strip_prefix("tier=") {
            if opt_tier.is_some() {
                return Err("DuplicateHeaderAttr: 'tier='".to_string());
            }
            opt_tier = Some(v.to_string());
        } else {
            return Err(format!("UnknownRoundtripHeaderAttr: '{part}'"));
        }
    }
    let target_lang = target_lang.ok_or_else(|| "MissingTargetAttr".to_string())?;
    let opt_tier = opt_tier.ok_or_else(|| "MissingTierAttr".to_string())?;
    let expected_header = format!("{FOOTER_BEGIN_PREFIX}target={target_lang} tier={opt_tier}");
    if header_line != expected_header {
        return Err(format!(
            "NonCanonicalFooterHeader: got '{header_line}', expected '{expected_header}'"
        ));
    }
    let exact_lang = match target_lang.as_str() {
        "cpp20" => {
            if !matches!(opt_tier.as_str(), "verified-opt" | "baseline") {
                return Err(format!("UnsupportedFooterOptTier(cpp20): '{opt_tier}'"));
            }
            SourceLang::Cpp20
        }
        "csharp13" => {
            if !matches!(opt_tier.as_str(), "verified-opt" | "baseline") {
                return Err(format!("UnsupportedFooterOptTier(csharp13): '{opt_tier}'"));
            }
            SourceLang::CSharp13
        }
        "origin-cpp20" | "origin-csharp13" => {
            if opt_tier != "paste-back" {
                return Err(format!(
                    "UnsupportedFooterOptTier({target_lang}): expected 'paste-back', got '{opt_tier}'"
                ));
            }
            SourceLang::Js
        }
        other => return Err(format!("UnsupportedFooterTargetLang: '{other}'")),
    };
    if find_line_anchored_footer_positions_for_lang(src, exact_lang) != vec![begin_idx] {
        return Err(
            "FooterLangRoleMismatch: footer position is not a unique top-level comment under declared target language"
                .to_string(),
        );
    }

    let seal_line = lines.next().ok_or_else(|| "MissingSealLine".to_string())?;
    let seal_hex = seal_line
        .strip_prefix(FOOTER_SEAL_PREFIX)
        .ok_or_else(|| "MalformedSealLine".to_string())?;
    let seal_vec = hex_decode_strict_lower(seal_hex)?;
    let seal_bytes: [u8; 32] = seal_vec
        .try_into()
        .map_err(|_| "InvalidSealByteLength: expected 32 bytes".to_string())?;

    let remaining_lines: Vec<&str> = lines.collect();
    let Some((&last_line, data_lines)) = remaining_lines.split_last() else {
        return Err("UnterminatedRoundtripFooter: missing '@babel-js-roundtrip-end'".to_string());
    };
    if last_line != FOOTER_END_LINE {
        return Err(format!(
            "TrailingBytesAfterFooterEnd: final line is '{last_line}', expected '{FOOTER_END_LINE}'"
        ));
    }
    if data_lines.is_empty() {
        return Err("EmptyFooterPayloadLines: expected at least one '@rt-data:' line".to_string());
    }

    let mut hex_concat = String::new();
    for (idx, &line) in data_lines.iter().enumerate() {
        let chunk = line
            .strip_prefix(FOOTER_DATA_PREFIX)
            .ok_or_else(|| format!("UnexpectedFooterLine: '{line}'"))?;
        if chunk.is_empty() || chunk.len() > 96 || (idx + 1 < data_lines.len() && chunk.len() != 96)
        {
            return Err(format!(
                "NonCanonicalFooterDataChunkLength: got {} chars on data line {idx}",
                chunk.len()
            ));
        }
        hex_concat.push_str(chunk);
    }

    let payload_bytes = hex_decode_strict_lower(&hex_concat)?;
    Ok(ParsedFooterEnvelope {
        live_body,
        target_lang,
        opt_tier,
        seal_bytes,
        payload_bytes,
    })
}

/// Summary of independent `"The Net"` outline & binary wire inspection.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IndependentOutlineCensus {
    /// Count of top-level JS functions found in `orig_js`.
    pub js_functions: usize,
    /// Count of top-level JS `type` record aliases found in `orig_js`.
    pub js_record_aliases: usize,
    /// Count of CST tokens verified in the `BJR1` `compact.rt` stream.
    pub cst_tokens_verified: usize,
    /// Count of CST tokens referencing the live target `MirProgram` pool (`0x80..=0x82`).
    pub mir_pool_ref_tokens: usize,
    /// Declared host axioms decoded from the `BJR1` stream.
    pub declared_axioms: Vec<String>,
    /// Decoded `crlf_mode` flag.
    pub crlf_mode: bool,
    /// Decoded `has_bom` flag.
    pub has_bom: bool,
}

/// Independently audit strict `() [] {}` Dyck pushdown balance over `LiveCode` bytes.
pub fn verify_strict_dyck_balance(
    label: &str,
    src: &str,
    roles: &[ByteRole],
    skip_fault: bool,
) -> Result<(), String> {
    if skip_fault {
        return Ok(());
    }
    let mut stack: Vec<(u8, usize)> = Vec::new();
    let mut line_no = 1usize;
    for (idx, &b) in src.as_bytes().iter().enumerate() {
        if b == b'\n' {
            line_no += 1;
            continue;
        }
        if roles.get(idx).copied() != Some(ByteRole::LiveCode) {
            continue;
        }
        match b {
            b'(' | b'[' | b'{' => stack.push((b, line_no)),
            b')' | b']' | b'}' => {
                let expected_open = match b {
                    b')' => b'(',
                    b']' => b'[',
                    b'}' => b'{',
                    _ => unreachable!(),
                };
                let Some((open_b, open_line)) = stack.pop() else {
                    return Err(format!(
                        "DyckUnderflow in {label}:{line_no}: unmatched closing '{}'",
                        b as char
                    ));
                };
                if open_b != expected_open {
                    return Err(format!(
                        "DyckMismatch in {label}:{line_no}: '{}' opened at line {open_line} closed by '{}'",
                        open_b as char, b as char
                    ));
                }
            }
            _ => {}
        }
    }
    if let Some((open_b, open_line)) = stack.pop() {
        return Err(format!(
            "DyckUnclosedAtEof in {label}: '{}' opened at line {open_line} never closed",
            open_b as char
        ));
    }
    Ok(())
}

/// Independent re-implementation of the `'Z'`-escaped identifier bijection (`Phase4TeamA` proved).
pub fn independent_sanitize_ident(raw: &str) -> String {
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

/// Extract top-level `function <name>(` and `type <Name> = {` names from `orig_js` using only
/// independent `LiveCode` byte scanning at brace depth `0`.
pub fn extract_js_top_outline(orig_js: &str, roles: &[ByteRole]) -> (Vec<String>, Vec<String>) {
    let (fns, recs_with_fields) = extract_js_top_outline_with_fields(orig_js, roles);
    (
        fns,
        recs_with_fields.into_iter().map(|(nm, _)| nm).collect(),
    )
}

fn extract_top_level_record_field_names(
    orig_js: &str,
    roles: &[ByteRole],
    open_brace: usize,
    close_brace: usize,
) -> Vec<String> {
    let bytes = orig_js.as_bytes();
    let is_ident_start = |b: u8| b.is_ascii_alphabetic() || b == b'_' || b == b'$';
    let is_ident_cont = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let is_member_head_at = |start_pos: usize| -> bool {
        let mut p = start_pos;
        while p < close_brace
            && (roles.get(p).copied() != Some(ByteRole::LiveCode) || bytes[p].is_ascii_whitespace())
        {
            p += 1;
        }
        if p >= close_brace || !is_ident_start(bytes[p]) {
            return false;
        }
        let mut w1_end = p;
        while w1_end < close_brace
            && roles.get(w1_end).copied() == Some(ByteRole::LiveCode)
            && is_ident_cont(bytes[w1_end])
        {
            w1_end += 1;
        }
        let w1 = &orig_js[p..w1_end];
        let mut after_w = w1_end;
        while after_w < close_brace
            && (roles.get(after_w).copied() != Some(ByteRole::LiveCode)
                || bytes[after_w].is_ascii_whitespace())
        {
            after_w += 1;
        }
        if w1 == "readonly"
            && after_w < close_brace
            && roles.get(after_w).copied() == Some(ByteRole::LiveCode)
            && is_ident_start(bytes[after_w])
        {
            let mut w2_end = after_w;
            while w2_end < close_brace
                && roles.get(w2_end).copied() == Some(ByteRole::LiveCode)
                && is_ident_cont(bytes[w2_end])
            {
                w2_end += 1;
            }
            after_w = w2_end;
            while after_w < close_brace
                && (roles.get(after_w).copied() != Some(ByteRole::LiveCode)
                    || bytes[after_w].is_ascii_whitespace())
            {
                after_w += 1;
            }
        }
        if after_w < close_brace
            && roles.get(after_w).copied() == Some(ByteRole::LiveCode)
            && bytes[after_w] == b'?'
        {
            after_w += 1;
            while after_w < close_brace
                && (roles.get(after_w).copied() != Some(ByteRole::LiveCode)
                    || bytes[after_w].is_ascii_whitespace())
            {
                after_w += 1;
            }
        }
        after_w < close_brace
            && roles.get(after_w).copied() == Some(ByteRole::LiveCode)
            && bytes[after_w] == b':'
    };
    let has_matching_angle_at_top = |lt_pos: usize| -> bool {
        let mut bd = 0usize;
        let mut pd = 0usize;
        let mut kd = 0usize;
        let mut ad = 1usize;
        let mut saw_extends = false;
        let mut j = lt_pos + 1;
        while j < close_brace && ad > 0 {
            if bytes[j] == b'\n'
                || bytes[j] == b'\r'
                || (j + 2 < close_brace
                    && bytes[j] == 0xE2
                    && bytes[j + 1] == 0x80
                    && (bytes[j + 2] == 0xA8 || bytes[j + 2] == 0xA9))
            {
                let step = if bytes[j] == 0xE2 { 3 } else { 1 };
                // `[R31-A-CRIT-03]` Vector C: Never pair `<` across a newline record-member boundary!
                if bd == 0 && pd == 0 && kd == 0 && is_member_head_at(j + step) {
                    return false;
                }
                j += step;
                continue;
            }
            if roles.get(j).copied() != Some(ByteRole::LiveCode) {
                j += 1;
                continue;
            }
            match bytes[j] {
                b'{' => bd += 1,
                b'}' => {
                    if bd == 0 {
                        return false;
                    }
                    bd -= 1;
                }
                b'(' => pd += 1,
                b')' => {
                    if pd == 0 {
                        return false;
                    }
                    pd -= 1;
                }
                b'[' => kd += 1,
                b']' => {
                    if kd == 0 {
                        return false;
                    }
                    kd -= 1;
                }
                b'=' if j + 1 < close_brace && bytes[j + 1] == b'>' => {
                    j += 2;
                    continue;
                }
                b'<' if bd == 0 && pd == 0 && kd == 0 => ad += 1,
                b'>' if bd == 0 && pd == 0 && kd == 0 => ad -= 1,
                b';' if bd == 0 && pd == 0 && kd == 0 && ad == 1 => return false,
                b'?' if bd == 0 && pd == 0 && kd == 0 && !saw_extends => return false,
                ch if bd == 0 && pd == 0 && kd == 0 && is_ident_start(ch) => {
                    let ws = j;
                    while j + 1 < close_brace
                        && roles.get(j + 1).copied() == Some(ByteRole::LiveCode)
                        && is_ident_cont(bytes[j + 1])
                    {
                        j += 1;
                    }
                    if &orig_js[ws..=j] == "extends" {
                        saw_extends = true;
                    }
                }
                _ => {}
            }
            j += 1;
        }
        ad == 0
    };
    let mut fields = Vec::new();
    let mut bdepth = 0usize;
    let mut pdepth = 0usize;
    let mut adepth = 0usize;
    let mut kdepth = 0usize;
    let mut qdepth = 0usize;
    let mut in_field_type = false;
    let mut prev_top_was_cont_op = false;
    let mut prev_top_was_ident_or_colon = false;
    let mut idx = open_brace + 1;
    while idx < close_brace {
        if bytes[idx] == b'\n'
            || bytes[idx] == b'\r'
            || (idx + 2 < close_brace
                && bytes[idx] == 0xE2
                && bytes[idx + 1] == 0x80
                && (bytes[idx + 2] == 0xA8 || bytes[idx + 2] == 0xA9))
        {
            let step = if bytes[idx] == 0xE2 { 3 } else { 1 };
            if bdepth == 0
                && pdepth == 0
                && adepth == 0
                && kdepth == 0
                && qdepth == 0
                && in_field_type
                && !prev_top_was_cont_op
                && is_member_head_at(idx + step)
            {
                in_field_type = false;
            }
            idx += step;
            continue;
        }
        if roles.get(idx).copied() == Some(ByteRole::Literal) {
            if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 {
                prev_top_was_cont_op = false;
                prev_top_was_ident_or_colon = false;
            }
            idx += 1;
            continue;
        }
        if roles.get(idx).copied() != Some(ByteRole::LiveCode) || bytes[idx].is_ascii_whitespace() {
            idx += 1;
            continue;
        }
        match bytes[idx] {
            b'{' => {
                bdepth += 1;
                prev_top_was_cont_op = false;
                prev_top_was_ident_or_colon = false;
                idx += 1;
            }
            b'}' => {
                bdepth = bdepth.saturating_sub(1);
                if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 {
                    prev_top_was_cont_op = false;
                    prev_top_was_ident_or_colon = false;
                }
                idx += 1;
            }
            b'(' => {
                pdepth += 1;
                prev_top_was_cont_op = false;
                prev_top_was_ident_or_colon = false;
                idx += 1;
            }
            b')' => {
                pdepth = pdepth.saturating_sub(1);
                if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 {
                    prev_top_was_cont_op = false;
                    prev_top_was_ident_or_colon = false;
                }
                idx += 1;
            }
            b'[' => {
                kdepth += 1;
                prev_top_was_cont_op = false;
                prev_top_was_ident_or_colon = false;
                idx += 1;
            }
            b']' => {
                kdepth = kdepth.saturating_sub(1);
                if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 {
                    prev_top_was_cont_op = false;
                    prev_top_was_ident_or_colon = false;
                }
                idx += 1;
            }
            b'<' => {
                if bdepth == 0
                    && pdepth == 0
                    && kdepth == 0
                    && prev_top_was_ident_or_colon
                    && has_matching_angle_at_top(idx)
                {
                    adepth += 1;
                }
                prev_top_was_cont_op = true;
                prev_top_was_ident_or_colon = false;
                idx += 1;
            }
            b'=' if idx + 1 < close_brace && bytes[idx + 1] == b'>' => {
                prev_top_was_cont_op = true;
                prev_top_was_ident_or_colon = false;
                idx += 2;
            }
            b'>' => {
                if bdepth == 0 && pdepth == 0 && kdepth == 0 && adepth > 0 {
                    adepth -= 1;
                }
                prev_top_was_cont_op = false;
                prev_top_was_ident_or_colon = false;
                idx += 1;
            }
            b',' | b';' => {
                if bdepth == 0 && pdepth == 0 && kdepth == 0 && adepth == 0 {
                    qdepth = 0;
                    in_field_type = false;
                    prev_top_was_cont_op = false;
                    prev_top_was_ident_or_colon = false;
                }
                idx += 1;
            }
            b'?' if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 => {
                qdepth += 1;
                prev_top_was_cont_op = true;
                prev_top_was_ident_or_colon = false;
                idx += 1;
            }
            b':' if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 => {
                qdepth = qdepth.saturating_sub(1);
                prev_top_was_cont_op = true;
                prev_top_was_ident_or_colon = true;
                idx += 1;
            }
            ch if bdepth == 0
                && pdepth == 0
                && adepth == 0
                && kdepth == 0
                && is_ident_start(ch) =>
            {
                let fs = idx;
                while idx < close_brace
                    && roles.get(idx).copied() == Some(ByteRole::LiveCode)
                    && is_ident_cont(bytes[idx])
                {
                    idx += 1;
                }
                let word = &orig_js[fs..idx];
                if qdepth == 0 && !prev_top_was_cont_op {
                    let mut look = idx;
                    while look < close_brace
                        && (roles.get(look).copied() != Some(ByteRole::LiveCode)
                            || bytes[look].is_ascii_whitespace())
                    {
                        look += 1;
                    }
                    if look < close_brace
                        && roles.get(look).copied() == Some(ByteRole::LiveCode)
                        && bytes[look] == b'?'
                    {
                        look += 1;
                        while look < close_brace
                            && (roles.get(look).copied() != Some(ByteRole::LiveCode)
                                || bytes[look].is_ascii_whitespace())
                        {
                            look += 1;
                        }
                    }
                    if look < close_brace
                        && roles.get(look).copied() == Some(ByteRole::LiveCode)
                        && bytes[look] == b':'
                    {
                        fields.push(word.to_string());
                        in_field_type = true;
                        qdepth = 0;
                        prev_top_was_cont_op = true;
                        prev_top_was_ident_or_colon = true;
                        idx = look + 1;
                        continue;
                    }
                }
                prev_top_was_cont_op = in_field_type
                    && matches!(
                        word,
                        "extends" | "keyof" | "typeof" | "unique" | "readonly" | "infer"
                    );
                prev_top_was_ident_or_colon = !prev_top_was_cont_op;
            }
            ch => {
                if bdepth == 0 && pdepth == 0 && adepth == 0 && kdepth == 0 {
                    prev_top_was_cont_op =
                        matches!(ch, b'.' | b'|' | b'&' | b'=' | b'+' | b'-' | b'*' | b'/');
                    prev_top_was_ident_or_colon = ch == b'=';
                }
                idx += 1;
            }
        }
    }
    fields
}

/// Extract top-level `function [*]` names and `type <Name> = { ... }` record layouts from JS `LiveCode` bytes.
pub fn extract_js_top_outline_with_fields(
    orig_js: &str,
    roles: &[ByteRole],
) -> (Vec<String>, Vec<(String, Vec<String>)>) {
    let bytes = orig_js.as_bytes();
    let n = bytes.len();
    let mut fns = Vec::new();
    let mut rec_aliases = Vec::new();
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut prev_top_live_byte: Option<u8> = None;
    let mut crossed_nl_since_top_live = true;
    let mut in_type_alias_rhs = false;
    let mut saw_esm_syntax = false;
    let mut top_qmark_depth = 0usize;
    let mut prev_top_was_stmt_label_cand = false;
    let mut i = 0usize;

    let is_ident_start = |b: u8| b.is_ascii_alphabetic() || b == b'_' || b == b'$';
    let is_ident_cont = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';

    // `[R31-A-MED-01]`: Pre-scan whole buffer for ESM syntax (`export`, static `import`, or `import.meta` at any depth)
    // so top-level `await` before a bottom-of-file `export` is accurately classified!
    {
        let mut p_bd = 0usize;
        let mut p_pd = 0usize;
        let mut p_kd = 0usize;
        let mut pi = 0usize;
        while pi < n {
            if roles.get(pi).copied() != Some(ByteRole::LiveCode) || bytes[pi].is_ascii_whitespace()
            {
                pi += 1;
                continue;
            }
            match bytes[pi] {
                b'{' => {
                    p_bd += 1;
                    pi += 1;
                }
                b'}' => {
                    p_bd = p_bd.saturating_sub(1);
                    pi += 1;
                }
                b'(' => {
                    p_pd += 1;
                    pi += 1;
                }
                b')' => {
                    p_pd = p_pd.saturating_sub(1);
                    pi += 1;
                }
                b'[' => {
                    p_kd += 1;
                    pi += 1;
                }
                b']' => {
                    p_kd = p_kd.saturating_sub(1);
                    pi += 1;
                }
                b if is_ident_start(b) => {
                    let ws = pi;
                    while pi < n
                        && roles.get(pi).copied() == Some(ByteRole::LiveCode)
                        && is_ident_cont(bytes[pi])
                    {
                        pi += 1;
                    }
                    let pw = &orig_js[ws..pi];
                    if pw == "export" || pw == "import" {
                        let mut dc = ws;
                        let after_member_dot = loop {
                            if dc == 0 {
                                break false;
                            }
                            dc -= 1;
                            if roles.get(dc).copied() == Some(ByteRole::Comment)
                                || (roles.get(dc).copied() == Some(ByteRole::LiveCode)
                                    && bytes[dc].is_ascii_whitespace())
                            {
                                continue;
                            }
                            if roles.get(dc).copied() == Some(ByteRole::LiveCode)
                                && bytes[dc] == b'.'
                            {
                                let is_sp = dc >= 2
                                    && roles.get(dc - 1).copied() == Some(ByteRole::LiveCode)
                                    && bytes[dc - 1] == b'.'
                                    && roles.get(dc - 2).copied() == Some(ByteRole::LiveCode)
                                    && bytes[dc - 2] == b'.';
                                let is_num_d = !is_sp
                                    && dc > 0
                                    && roles.get(dc - 1).copied() == Some(ByteRole::LiveCode)
                                    && bytes[dc - 1].is_ascii_digit();
                                break !is_sp && !is_num_d;
                            }
                            break false;
                        };
                        if !after_member_dot {
                            let mut nx = pi;
                            while nx < n
                                && (bytes[nx].is_ascii_whitespace()
                                    || roles.get(nx).copied() == Some(ByteRole::Comment))
                            {
                                nx += 1;
                            }
                            if pw == "import" && nx < n && bytes[nx] == b'.' {
                                let mut mnx = nx + 1;
                                while mnx < n
                                    && (bytes[mnx].is_ascii_whitespace()
                                        || roles.get(mnx).copied() == Some(ByteRole::Comment))
                                {
                                    mnx += 1;
                                }
                                if mnx + 4 <= n
                                    && &bytes[mnx..mnx + 4] == b"meta"
                                    && (mnx + 4 == n || !is_ident_cont(bytes[mnx + 4]))
                                {
                                    saw_esm_syntax = true;
                                    break;
                                }
                            }
                            if p_bd == 0 && p_pd == 0 && p_kd == 0 && nx < n {
                                let id_u = is_ident_start(bytes[nx])
                                    || (bytes[nx] == b'\\' && nx + 1 < n && bytes[nx + 1] == b'u');
                                if (pw == "export" && (matches!(bytes[nx], b'*' | b'{') || id_u))
                                    || (pw == "import"
                                        && (matches!(bytes[nx], b'"' | b'\'' | b'*' | b'{')
                                            || id_u))
                                {
                                    saw_esm_syntax = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                _ => {
                    pi += 1;
                }
            }
        }
    }

    while i < n {
        if bytes[i] == b'\n'
            || bytes[i] == b'\r'
            || (i + 2 < n
                && bytes[i] == 0xE2
                && bytes[i + 1] == 0x80
                && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9))
        {
            if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                crossed_nl_since_top_live = true;
            }
            i += if bytes[i] == 0xE2 { 3 } else { 1 };
            continue;
        }
        if roles.get(i).copied() == Some(ByteRole::Literal) {
            // `[R29-A-CRIT-06]` & `[R29-B-CRIT-06]`: String, template, and RegExp literals end an expression
            // token at top level so subsequent ASI newlines (`const s = "hi"\nfunction f(){}`) set `at_stmt_head = true`!
            if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                prev_top_live_byte = Some(b'"');
                crossed_nl_since_top_live = false;
            }
            i += 1;
            continue;
        }
        if roles.get(i).copied() != Some(ByteRole::LiveCode) || bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match bytes[i] {
            b'{' => {
                brace_depth += 1;
                i += 1;
            }
            b'}' => {
                brace_depth = brace_depth.saturating_sub(1);
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    // `[R31-B-CRIT-06]`: Inside `type Cond = { a: number } extends ...`, keep `in_type_alias_rhs`
                    // active when `{ ... }` is followed by `extends`, `|`, `&`, `[`, `?`, or `:`!
                    if in_type_alias_rhs {
                        let mut pk = i + 1;
                        while pk < n
                            && (bytes[pk].is_ascii_whitespace()
                                || roles.get(pk).copied() == Some(ByteRole::Comment))
                        {
                            pk += 1;
                        }
                        let continues_type =
                            if pk < n && roles.get(pk).copied() == Some(ByteRole::LiveCode) {
                                matches!(bytes[pk], b'|' | b'&' | b'[' | b'?' | b':')
                                    || (pk + 7 <= n
                                        && &bytes[pk..pk + 7] == b"extends"
                                        && (pk + 7 == n || !is_ident_cont(bytes[pk + 7])))
                            } else {
                                false
                            };
                        prev_top_live_byte = Some(if continues_type { b't' } else { b'}' });
                        if !continues_type {
                            in_type_alias_rhs = false;
                        }
                    } else {
                        prev_top_live_byte = Some(b'}');
                    }
                    prev_top_was_stmt_label_cand = false;
                    crossed_nl_since_top_live = false;
                }
                i += 1;
            }
            b'(' => {
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    prev_top_live_byte = Some(b')');
                    crossed_nl_since_top_live = false;
                }
                i += 1;
            }
            b'[' => {
                bracket_depth += 1;
                i += 1;
            }
            b']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    prev_top_live_byte = Some(b']');
                    crossed_nl_since_top_live = false;
                }
                i += 1;
            }
            b if is_ident_start(b) => {
                let start = i;
                while i < n
                    && roles.get(i).copied() == Some(ByteRole::LiveCode)
                    && is_ident_cont(bytes[i])
                {
                    i += 1;
                }
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    let word = &orig_js[start..i];
                    let raw_at_stmt_head = match prev_top_live_byte {
                        None | Some(b';' | b'}') => true,
                        Some(
                            b'=' | b':' | b',' | b'(' | b'[' | b'?' | b'+' | b'-' | b'*' | b'/'
                            | b'%' | b'&' | b'|' | b'^' | b'!' | b'<' | b'>' | b'~' | b'.',
                        ) => false,
                        Some(_) => crossed_nl_since_top_live,
                    };
                    // `[R32-B-CRIT-04]`: Keep `in_type_alias_rhs` across multi-line `type Cond = number\n extends ...`!
                    let at_stmt_head = raw_at_stmt_head
                        && !(in_type_alias_rhs
                            && matches!(word, "extends" | "keyof" | "infer" | "readonly"));
                    if at_stmt_head {
                        in_type_alias_rhs = false;
                        top_qmark_depth = 0;
                        // `[R32-B-CRIT-04]`: Handle ALL valid JS statement labels (`lbl:`, `async:`, `let:`, `type:`, etc.)!
                        let mut llook = i;
                        while llook < n
                            && (bytes[llook].is_ascii_whitespace()
                                || roles.get(llook).copied() == Some(ByteRole::Comment))
                        {
                            llook += 1;
                        }
                        if llook < n
                            && roles.get(llook).copied() == Some(ByteRole::LiveCode)
                            && bytes[llook] == b':'
                            && word != "default"
                        {
                            prev_top_live_byte = Some(b';');
                            prev_top_was_stmt_label_cand = false;
                            crossed_nl_since_top_live = true;
                            i = llook + 1;
                            continue;
                        }
                    }
                    prev_top_was_stmt_label_cand = false;
                    if matches!(word, "export" | "default" | "async") && at_stmt_head {
                        if word == "export" {
                            saw_esm_syntax = true;
                        }
                        // Keep statement-head status across `export [default] [async] function`!
                        prev_top_live_byte = None;
                        crossed_nl_since_top_live = true;
                    } else if word == "function" && at_stmt_head {
                        prev_top_live_byte = Some(b'n');
                        crossed_nl_since_top_live = false;
                        let mut k = i;
                        while k < n
                            && (bytes[k].is_ascii_whitespace()
                                || roles.get(k).copied() == Some(ByteRole::Comment))
                        {
                            k += 1;
                        }
                        if k < n
                            && roles.get(k).copied() == Some(ByteRole::LiveCode)
                            && bytes[k] == b'*'
                        {
                            k += 1;
                            while k < n
                                && (bytes[k].is_ascii_whitespace()
                                    || roles.get(k).copied() == Some(ByteRole::Comment))
                            {
                                k += 1;
                            }
                        }
                        let ns = k;
                        while k < n
                            && roles.get(k).copied() == Some(ByteRole::LiveCode)
                            && is_ident_cont(bytes[k])
                        {
                            k += 1;
                        }
                        if k > ns {
                            fns.push(orig_js[ns..k].to_string());
                        }
                    } else if word == "type" && at_stmt_head {
                        prev_top_live_byte = Some(b'e');
                        crossed_nl_since_top_live = false;
                        let mut k = i;
                        let mut nl_after_type = false;
                        while k < n
                            && (bytes[k].is_ascii_whitespace()
                                || roles.get(k).copied() == Some(ByteRole::Comment))
                        {
                            if bytes[k] == b'\n'
                                || bytes[k] == b'\r'
                                || (k + 2 < n
                                    && bytes[k] == 0xE2
                                    && bytes[k + 1] == 0x80
                                    && (bytes[k + 2] == 0xA8 || bytes[k + 2] == 0xA9))
                            {
                                nl_after_type = true;
                            }
                            k += 1;
                        }
                        let ns = k;
                        while !nl_after_type
                            && k < n
                            && roles.get(k).copied() == Some(ByteRole::LiveCode)
                            && is_ident_cont(bytes[k])
                        {
                            k += 1;
                        }
                        if !nl_after_type && k > ns {
                            let alias_name = orig_js[ns..k].to_string();
                            // `[R32-A-HIGH-01]` & `[R32-B-CRIT-04]`: Skip optional `<...>` generic type parameters!
                            while k < n
                                && (bytes[k].is_ascii_whitespace()
                                    || roles.get(k).copied() == Some(ByteRole::Comment))
                            {
                                k += 1;
                            }
                            if k < n
                                && roles.get(k).copied() == Some(ByteRole::LiveCode)
                                && bytes[k] == b'<'
                            {
                                let mut ad = 1usize;
                                let mut bd = 0usize;
                                let mut pd = 0usize;
                                let mut kd = 0usize;
                                k += 1;
                                while k < n && ad > 0 {
                                    if roles.get(k).copied() == Some(ByteRole::LiveCode) {
                                        match bytes[k] {
                                            b'{' => bd += 1,
                                            b'}' => bd = bd.saturating_sub(1),
                                            b'(' => pd += 1,
                                            b')' => pd = pd.saturating_sub(1),
                                            b'[' => kd += 1,
                                            b']' => kd = kd.saturating_sub(1),
                                            b'=' if k + 1 < n && bytes[k + 1] == b'>' => {
                                                k += 2;
                                                continue;
                                            }
                                            b'<' if bd == 0 && pd == 0 && kd == 0 => ad += 1,
                                            b'>' if bd == 0 && pd == 0 && kd == 0 => ad -= 1,
                                            _ => {}
                                        }
                                    }
                                    k += 1;
                                }
                            }
                            let mut saw_eq = false;
                            while k < n
                                && (bytes[k].is_ascii_whitespace()
                                    || roles.get(k).copied() == Some(ByteRole::Comment)
                                    || bytes[k] == b'=')
                            {
                                if bytes[k] == b'=' {
                                    saw_eq = true;
                                }
                                k += 1;
                            }
                            let eq_end = k;
                            while k < n
                                && (bytes[k].is_ascii_whitespace()
                                    || roles.get(k).copied() == Some(ByteRole::Comment)
                                    || bytes[k] == b'(')
                            {
                                k += 1;
                            }
                            if saw_eq {
                                in_type_alias_rhs = true;
                                prev_top_live_byte = Some(b'=');
                                crossed_nl_since_top_live = false;
                            }
                            if k < n && bytes[k] == b'{' {
                                // Scan to matching `}` so `type Row = { x: number }[];` (an Array alias!),
                                // `type Consumer = ({ x: number })\n => number;` (`[R35-A-HIGH-01]`), and
                                // `type NotARec = { x: number }\n extends ...` (`[R32-B-CRIT-04]`) are distinguished!
                                let open_b = k;
                                let mut bdepth = 1usize;
                                let mut m = k + 1;
                                while m < n && bdepth > 0 {
                                    if roles.get(m).copied() == Some(ByteRole::LiveCode) {
                                        if bytes[m] == b'{' {
                                            bdepth += 1;
                                        } else if bytes[m] == b'}' {
                                            bdepth -= 1;
                                        }
                                    }
                                    m += 1;
                                }
                                let close_b = m.saturating_sub(1);
                                let mut crossed_newline = false;
                                while m < n
                                    && (bytes[m].is_ascii_whitespace()
                                        || roles.get(m).copied() == Some(ByteRole::Comment)
                                        || (roles.get(m).copied() == Some(ByteRole::LiveCode)
                                            && bytes[m] == b')'))
                                {
                                    if bytes[m] == b'\n'
                                        || bytes[m] == b'\r'
                                        || (m + 2 < n
                                            && bytes[m] == 0xE2
                                            && bytes[m + 1] == 0x80
                                            && (bytes[m + 2] == 0xA8 || bytes[m + 2] == 0xA9))
                                    {
                                        crossed_newline = true;
                                    }
                                    m += 1;
                                }
                                let followed_by_type_op = m < n
                                    && (matches!(bytes[m], b'[' | b'|' | b'&' | b'?' | b':')
                                        || (m + 2 <= n && &bytes[m..m + 2] == b"=>")
                                        || (m + 7 <= n
                                            && &bytes[m..m + 7] == b"extends"
                                            && (m + 7 == n || !is_ident_cont(bytes[m + 7]))));
                                if bdepth == 0
                                    && !followed_by_type_op
                                    && (m >= n || bytes[m] == b';' || crossed_newline)
                                {
                                    let fnames = extract_top_level_record_field_names(
                                        orig_js, roles, open_b, close_b,
                                    );
                                    rec_aliases.push((alias_name, fnames));
                                }
                            }
                            if saw_eq {
                                // `[R33-A-HIGH-02]` #1 & `[R35-A-HIGH-01]`: Advance `i` past `<...> =` (NOT `(`)
                                // so `(` still updates `paren_depth` while `{ a: number }` inside `<T extends ...>` is skipped!
                                i = eq_end;
                                continue;
                            }
                        }
                    } else if word == "import" && at_stmt_head {
                        // Top-level `import` not followed by `(` or `.` is ESM!
                        let mut nx = i;
                        while nx < n
                            && (bytes[nx].is_ascii_whitespace()
                                || roles.get(nx).copied() == Some(ByteRole::Comment))
                        {
                            nx += 1;
                        }
                        if nx < n && bytes[nx] != b'(' && bytes[nx] != b'.' {
                            saw_esm_syntax = true;
                        }
                        prev_top_live_byte = Some(bytes[i - 1]);
                        crossed_nl_since_top_live = false;
                    } else if prev_top_live_byte != Some(b'.')
                        && (matches!(
                            word,
                            "typeof" | "delete" | "new" | "in" | "instanceof" | "else" | "do"
                        ) || (word == "void" && !in_type_alias_rhs)
                            || (word == "await" && saw_esm_syntax)
                            || (in_type_alias_rhs && matches!(word, "extends" | "keyof" | "infer")))
                    {
                        prev_top_live_byte = Some(b'=');
                        crossed_nl_since_top_live = false;
                    } else if matches!(word, "return" | "throw") {
                        prev_top_live_byte = Some(b'n');
                        crossed_nl_since_top_live = false;
                    } else {
                        prev_top_live_byte = Some(bytes[i - 1]);
                        crossed_nl_since_top_live = false;
                    }
                }
            }
            other
                if (other == b'+' || other == b'-')
                    && i + 1 < n
                    && roles.get(i + 1).copied() == Some(ByteRole::LiveCode)
                    && bytes[i + 1] == other =>
            {
                // `[R28-A-HIGH-03]` & `[R28-B-CRIT-05]`: Distinguish postfix `c++` / `c--` (which ends an expression
                // and triggers ASI across `\n`!) from prefix `++c` / `--c`!
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    let is_postfix = !crossed_nl_since_top_live
                        && prev_top_live_byte.is_some_and(|pb| {
                            pb.is_ascii_alphanumeric() || matches!(pb, b'_' | b'$' | b')' | b']')
                        });
                    prev_top_live_byte = Some(if is_postfix { b'p' } else { other });
                    crossed_nl_since_top_live = false;
                }
                i += 2;
            }
            b'!' if !(i + 1 < n
                && roles.get(i + 1).copied() == Some(ByteRole::LiveCode)
                && bytes[i + 1] == b'=') =>
            {
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    let rparen_was_ctrl = prev_top_live_byte == Some(b')') && {
                        let mut cur_r = i;
                        let mut rp_opt = None;
                        while cur_r > 0 {
                            cur_r -= 1;
                            if roles.get(cur_r).copied() == Some(ByteRole::LiveCode)
                                && !bytes[cur_r].is_ascii_whitespace()
                            {
                                if bytes[cur_r] == b')' {
                                    rp_opt = Some(cur_r);
                                }
                                break;
                            }
                        }
                        rp_opt.is_some_and(|rp| {
                            let mut pd = 1usize;
                            let mut q = rp;
                            while q > 0 && pd > 0 {
                                q -= 1;
                                if roles.get(q).copied() == Some(ByteRole::LiveCode) {
                                    if bytes[q] == b')' {
                                        pd += 1;
                                    } else if bytes[q] == b'(' {
                                        pd -= 1;
                                    }
                                }
                            }
                            if pd != 0 {
                                return false;
                            }
                            let mut kw_e = q;
                            while kw_e > 0
                                && (roles.get(kw_e - 1).copied() != Some(ByteRole::LiveCode)
                                    || bytes[kw_e - 1].is_ascii_whitespace())
                            {
                                kw_e -= 1;
                            }
                            if kw_e == 0 || !is_ident_cont(bytes[kw_e - 1]) {
                                return false;
                            }
                            let end_k = kw_e - 1;
                            let mut start_k = end_k;
                            while start_k > 0
                                && roles.get(start_k - 1).copied() == Some(ByteRole::LiveCode)
                                && is_ident_cont(bytes[start_k - 1])
                            {
                                start_k -= 1;
                            }
                            matches!(
                                &orig_js[start_k..=end_k],
                                "if" | "while" | "for" | "with" | "await"
                            )
                        })
                    };
                    let is_postfix_nonnull = !crossed_nl_since_top_live
                        && !rparen_was_ctrl
                        && prev_top_live_byte.is_some_and(|pb| {
                            pb.is_ascii_alphanumeric()
                                || matches!(pb, b'_' | b'$' | b')' | b']' | b'"')
                        });
                    prev_top_live_byte = Some(if is_postfix_nonnull { b'p' } else { b'!' });
                    crossed_nl_since_top_live = false;
                }
                i += 1;
            }
            other => {
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 {
                    if other == b';' {
                        in_type_alias_rhs = false;
                        top_qmark_depth = 0;
                        prev_top_live_byte = Some(b';');
                    } else if other == b'?'
                        && i + 1 < n
                        && !(roles.get(i + 1).copied() == Some(ByteRole::LiveCode)
                            && (bytes[i + 1] == b'.' || bytes[i + 1] == b'?'))
                    {
                        top_qmark_depth += 1;
                        prev_top_live_byte = Some(b'?');
                    } else if other == b':' {
                        if top_qmark_depth > 0 {
                            top_qmark_depth -= 1;
                            prev_top_live_byte = Some(b':');
                        } else if !in_type_alias_rhs && prev_top_was_stmt_label_cand {
                            // `[R31-A-CRIT-03]` Vector B: Statement label `lbl:\nfunction f(){}` restores statement head!
                            prev_top_live_byte = Some(b';');
                        } else {
                            prev_top_live_byte = Some(b':');
                        }
                    } else if other == b'>'
                        && !(i > 0
                            && roles.get(i - 1).copied() == Some(ByteRole::LiveCode)
                            && bytes[i - 1] == b'=')
                        && bytes.get(i + 1) != Some(&b'=')
                        && (in_type_alias_rhs || {
                            // `[R33-B-CRIT-04]` #1 & `[R34-A-CRIT-02]`/`[R34-B-CRIT-03]`: Also normalize nested
                            // generic closing `>` / `>>` (`let box: Array<Array<number>>\n`) and union/intersection types!
                            let mut ad = 1i32;
                            let mut bd = 0i32;
                            let mut pd = 0i32;
                            let mut kd = 0i32;
                            let mut cg = i;
                            let mut open_lt = None;
                            let mut saw_q_or_colon_top = false;
                            while cg > 0 && ad > 0 {
                                cg -= 1;
                                if roles.get(cg).copied() != Some(ByteRole::LiveCode) {
                                    continue;
                                }
                                if cg > 0
                                    && bytes[cg] == b'>'
                                    && roles.get(cg - 1).copied() == Some(ByteRole::LiveCode)
                                    && bytes[cg - 1] == b'='
                                {
                                    cg -= 1;
                                    continue;
                                }
                                match bytes[cg] {
                                    b'}' => bd += 1,
                                    b'{' => {
                                        if bd == 0 {
                                            break;
                                        }
                                        bd -= 1;
                                    }
                                    b')' => pd += 1,
                                    b'(' => {
                                        if pd == 0 {
                                            break;
                                        }
                                        pd -= 1;
                                    }
                                    b']' => kd += 1,
                                    b'[' => {
                                        if kd == 0 {
                                            break;
                                        }
                                        kd -= 1;
                                    }
                                    b';' | b'+' | b'*' | b'/' | b'%' | b'^' | b'!' | b'~'
                                        if bd == 0 && pd == 0 && kd == 0 =>
                                    {
                                        break;
                                    }
                                    b'?' | b':' if bd == 0 && pd == 0 && kd == 0 => {
                                        saw_q_or_colon_top = true;
                                    }
                                    b'&' if bd == 0
                                        && pd == 0
                                        && kd == 0
                                        && cg > 0
                                        && roles.get(cg - 1).copied()
                                            == Some(ByteRole::LiveCode)
                                        && bytes[cg - 1] == b'&' =>
                                    {
                                        break;
                                    }
                                    b'|' if bd == 0
                                        && pd == 0
                                        && kd == 0
                                        && cg > 0
                                        && roles.get(cg - 1).copied()
                                            == Some(ByteRole::LiveCode)
                                        && bytes[cg - 1] == b'|' =>
                                    {
                                        break;
                                    }
                                    b'=' if bd == 0 && pd == 0 && kd == 0 => {
                                        break;
                                    }
                                    b'>' if bd == 0 && pd == 0 && kd == 0 => ad += 1,
                                    b'<' if bd == 0 && pd == 0 && kd == 0 => {
                                        ad -= 1;
                                        if ad == 0 {
                                            open_lt = Some(cg);
                                            break;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            open_lt.is_some_and(|lt_p| {
                                if saw_q_or_colon_top {
                                    let mut has_ext = false;
                                    let mut ei = lt_p + 1;
                                    while ei + 7 <= i {
                                        if roles.get(ei).copied() == Some(ByteRole::LiveCode)
                                            && &bytes[ei..ei + 7] == b"extends"
                                            && !is_ident_cont(bytes[ei - 1])
                                            && !is_ident_cont(bytes[ei + 7])
                                        {
                                            has_ext = true;
                                            break;
                                        }
                                        ei += 1;
                                    }
                                    if !has_ext {
                                        return false;
                                    }
                                }
                                let mut p0 = lt_p;
                                while p0 > 0
                                    && (roles.get(p0 - 1).copied() == Some(ByteRole::Comment)
                                        || (roles.get(p0 - 1).copied() == Some(ByteRole::LiveCode)
                                            && bytes[p0 - 1].is_ascii_whitespace()))
                                {
                                    p0 -= 1;
                                }
                                if p0 == 0
                                    || roles.get(p0 - 1).copied() != Some(ByteRole::LiveCode)
                                    || !is_ident_cont(bytes[p0 - 1])
                                {
                                    return false;
                                }
                                let first_ke = p0 - 1;
                                let mut first_ks = first_ke;
                                while first_ks > 0
                                    && roles.get(first_ks - 1).copied() == Some(ByteRole::LiveCode)
                                    && is_ident_cont(bytes[first_ks - 1])
                                {
                                    first_ks -= 1;
                                }
                                let has_dot_before = {
                                    let mut dp = first_ks;
                                    while dp > 0
                                        && (roles.get(dp - 1).copied() == Some(ByteRole::Comment)
                                            || (roles.get(dp - 1).copied()
                                                == Some(ByteRole::LiveCode)
                                                && bytes[dp - 1].is_ascii_whitespace()))
                                    {
                                        dp -= 1;
                                    }
                                    dp > 0
                                        && roles.get(dp - 1).copied() == Some(ByteRole::LiveCode)
                                        && bytes[dp - 1] == b'.'
                                };
                                if !has_dot_before
                                    && matches!(
                                        &orig_js[first_ks..=first_ke],
                                        "number"
                                            | "string"
                                            | "boolean"
                                            | "void"
                                            | "any"
                                            | "unknown"
                                            | "never"
                                            | "null"
                                            | "undefined"
                                            | "bigint"
                                            | "symbol"
                                            | "object"
                                            | "as"
                                            | "satisfies"
                                            | "extends"
                                            | "let"
                                            | "const"
                                            | "var"
                                            | "return"
                                            | "function"
                                            | "if"
                                            | "while"
                                            | "for"
                                    )
                                {
                                    return false;
                                }
                                let mut p = first_ks;
                                let mut prev_was_dot = false;
                                let mut prev_was_digits = false;
                                loop {
                                    while p > 0
                                        && (roles.get(p - 1).copied() == Some(ByteRole::Comment)
                                            || (roles.get(p - 1).copied()
                                                == Some(ByteRole::LiveCode)
                                                && bytes[p - 1].is_ascii_whitespace()))
                                    {
                                        p -= 1;
                                    }
                                    if p == 0 {
                                        return false;
                                    }
                                    if roles.get(p - 1).copied() == Some(ByteRole::Literal) {
                                        p -= 1;
                                        while p > 0
                                            && roles.get(p - 1).copied() == Some(ByteRole::Literal)
                                        {
                                            p -= 1;
                                        }
                                        prev_was_dot = false;
                                        prev_was_digits = false;
                                        continue;
                                    }
                                    if roles.get(p - 1).copied() != Some(ByteRole::LiveCode) {
                                        return false;
                                    }
                                    let tb = bytes[p - 1];
                                    if tb == b'.' {
                                        prev_was_dot = true;
                                        prev_was_digits = false;
                                        p -= 1;
                                        continue;
                                    }
                                    if matches!(tb, b'|' | b'&') {
                                        prev_was_dot = false;
                                        prev_was_digits = false;
                                        p -= 1;
                                        continue;
                                    }
                                    if tb == b'-' && prev_was_digits {
                                        prev_was_dot = false;
                                        prev_was_digits = false;
                                        p -= 1;
                                        continue;
                                    }
                                    if tb == b':' && top_qmark_depth == 0 {
                                        // Verify this `:` is NOT a ternary `:` (`? ... :`) or label (`lbl:`)!
                                        let mut cp = p - 1;
                                        while cp > 0
                                            && (roles.get(cp - 1).copied()
                                                == Some(ByteRole::Comment)
                                                || (roles.get(cp - 1).copied()
                                                    == Some(ByteRole::LiveCode)
                                                    && bytes[cp - 1].is_ascii_whitespace()))
                                        {
                                            cp -= 1;
                                        }
                                        if cp == 0
                                            || roles.get(cp - 1).copied()
                                                != Some(ByteRole::LiveCode)
                                        {
                                            return false;
                                        }
                                        let mut qscan = cp;
                                        let mut qbal = 0i32;
                                        while qscan > 0 {
                                            qscan -= 1;
                                            if roles.get(qscan).copied() == Some(ByteRole::LiveCode)
                                            {
                                                match bytes[qscan] {
                                                    b';' | b'{' | b'}' => break,
                                                    b':' => qbal -= 1,
                                                    b'?' => {
                                                        qbal += 1;
                                                        if qbal > 0 {
                                                            return false;
                                                        }
                                                    }
                                                    _ => {}
                                                }
                                            }
                                        }
                                        let before_colon = bytes[cp - 1];
                                        if before_colon == b')' {
                                            return true;
                                        }
                                        if is_ident_cont(before_colon) {
                                            let mut is = cp - 1;
                                            while is > 0
                                                && roles.get(is - 1).copied()
                                                    == Some(ByteRole::LiveCode)
                                                && is_ident_cont(bytes[is - 1])
                                            {
                                                is -= 1;
                                            }
                                            while is > 0
                                                && (roles.get(is - 1).copied()
                                                    == Some(ByteRole::Comment)
                                                    || (roles.get(is - 1).copied()
                                                        == Some(ByteRole::LiveCode)
                                                        && bytes[is - 1].is_ascii_whitespace()))
                                            {
                                                is -= 1;
                                            }
                                            if is >= 3 {
                                                let mut kw_s = is;
                                                while kw_s > 0
                                                    && roles.get(kw_s - 1).copied()
                                                        == Some(ByteRole::LiveCode)
                                                    && is_ident_cont(bytes[kw_s - 1])
                                                {
                                                    kw_s -= 1;
                                                }
                                                if matches!(
                                                    &orig_js[kw_s..is],
                                                    "let" | "const" | "var"
                                                ) {
                                                    return true;
                                                }
                                            }
                                        }
                                        return false;
                                    }
                                    if matches!(tb, b']' | b')' | b'}' | b'>') {
                                        prev_was_dot = false;
                                        prev_was_digits = false;
                                        if tb == b'>'
                                            && p >= 2
                                            && roles.get(p - 2).copied() == Some(ByteRole::LiveCode)
                                            && bytes[p - 2] == b'='
                                        {
                                            p -= 2;
                                            continue;
                                        }
                                        let (open_ch, close_ch) = match tb {
                                            b']' => (b'[', b']'),
                                            b')' => (b'(', b')'),
                                            b'}' => (b'{', b'}'),
                                            _ => (b'<', b'>'),
                                        };
                                        let mut d = 1i32;
                                        p -= 1;
                                        while p > 0 && d > 0 {
                                            p -= 1;
                                            if roles.get(p).copied() == Some(ByteRole::LiveCode) {
                                                if close_ch == b'>'
                                                    && p > 0
                                                    && bytes[p] == b'>'
                                                    && roles.get(p - 1).copied()
                                                        == Some(ByteRole::LiveCode)
                                                    && bytes[p - 1] == b'='
                                                {
                                                    p -= 1;
                                                    continue;
                                                }
                                                if bytes[p] == close_ch {
                                                    d += 1;
                                                } else if bytes[p] == open_ch {
                                                    d -= 1;
                                                } else if bytes[p] == b';' {
                                                    return false;
                                                }
                                            }
                                        }
                                        if d != 0 {
                                            return false;
                                        }
                                        continue;
                                    }
                                    if is_ident_cont(tb) {
                                        let ke = p - 1;
                                        let mut ks = ke;
                                        while ks > 0
                                            && roles.get(ks - 1).copied()
                                                == Some(ByteRole::LiveCode)
                                            && is_ident_cont(bytes[ks - 1])
                                        {
                                            ks -= 1;
                                        }
                                        let kw = &orig_js[ks..=ke];
                                        let dot_before_kw = {
                                            let mut dp = ks;
                                            while dp > 0
                                                && (roles.get(dp - 1).copied()
                                                    == Some(ByteRole::Comment)
                                                    || (roles.get(dp - 1).copied()
                                                        == Some(ByteRole::LiveCode)
                                                        && bytes[dp - 1].is_ascii_whitespace()))
                                            {
                                                dp -= 1;
                                            }
                                            dp > 0
                                                && roles.get(dp - 1).copied()
                                                    == Some(ByteRole::LiveCode)
                                                && bytes[dp - 1] == b'.'
                                        };
                                        if !prev_was_dot
                                            && !dot_before_kw
                                            && matches!(kw, "as" | "satisfies" | "extends")
                                        {
                                            if kw == "extends" {
                                                return true;
                                            }
                                            // Verify same-line value-ending token before `as` / `satisfies` (`[R35-B-CRIT-02]`)!
                                            let mut vp = ks;
                                            let mut crossed_nl = false;
                                            while vp > 0
                                                && (roles.get(vp - 1).copied()
                                                    == Some(ByteRole::Comment)
                                                    || (roles.get(vp - 1).copied()
                                                        == Some(ByteRole::LiveCode)
                                                        && bytes[vp - 1].is_ascii_whitespace()))
                                            {
                                                if matches!(bytes[vp - 1], b'\n' | b'\r') {
                                                    crossed_nl = true;
                                                }
                                                vp -= 1;
                                            }
                                            if vp == 0 || crossed_nl {
                                                return false;
                                            }
                                            if roles.get(vp - 1).copied() == Some(ByteRole::Literal)
                                            {
                                                return true;
                                            }
                                            if roles.get(vp - 1).copied()
                                                != Some(ByteRole::LiveCode)
                                            {
                                                return false;
                                            }
                                            let vb = bytes[vp - 1];
                                            if matches!(vb, b')' | b']' | b'}' | b'!')
                                                || vb.is_ascii_digit()
                                            {
                                                return true;
                                            }
                                            if is_ident_cont(vb) {
                                                let mut vs = vp - 1;
                                                while vs > 0
                                                    && roles.get(vs - 1).copied()
                                                        == Some(ByteRole::LiveCode)
                                                    && is_ident_cont(bytes[vs - 1])
                                                {
                                                    vs -= 1;
                                                }
                                                return !matches!(
                                                    &orig_js[vs..vp],
                                                    "return"
                                                        | "throw"
                                                        | "case"
                                                        | "delete"
                                                        | "void"
                                                        | "typeof"
                                                        | "await"
                                                        | "yield"
                                                        | "new"
                                                        | "in"
                                                        | "instanceof"
                                                        | "of"
                                                        | "else"
                                                        | "do"
                                                        | "let"
                                                        | "const"
                                                        | "var"
                                                        | "function"
                                                        | "if"
                                                        | "while"
                                                        | "for"
                                                        | "as"
                                                        | "satisfies"
                                                        | "extends"
                                                );
                                            }
                                            return false;
                                        }
                                        if !dot_before_kw
                                            && matches!(
                                                kw,
                                                "let"
                                                    | "const"
                                                    | "var"
                                                    | "return"
                                                    | "function"
                                                    | "if"
                                                    | "while"
                                                    | "for"
                                            )
                                        {
                                            return false;
                                        }
                                        prev_was_dot = false;
                                        prev_was_digits =
                                            bytes[ks..=ke].iter().all(u8::is_ascii_digit);
                                        p = ks;
                                        continue;
                                    }
                                    return false;
                                }
                            })
                        })
                    {
                        // `[R31-A-CRIT-03]` Vector B, `[R31-B-CRIT-06]`, & `[R33-B-CRIT-04]`: Generic type closing `>`!
                        prev_top_live_byte = Some(b't');
                    } else if other == b'.'
                        && i > 0
                        && roles.get(i - 1).copied() == Some(ByteRole::LiveCode)
                        && bytes[i - 1].is_ascii_digit()
                    {
                        // `[R31-A-CRIT-03]` Vector A & `[R31-B-CRIT-06]`: Trailing-dot `DecimalLiteral` `1.\n`!
                        let mut ns = i - 1;
                        while ns > 0
                            && roles.get(ns - 1).copied() == Some(ByteRole::LiveCode)
                            && (bytes[ns - 1].is_ascii_digit() || bytes[ns - 1] == b'_')
                        {
                            ns -= 1;
                        }
                        let is_num_dot = ns == 0
                            || roles.get(ns - 1).copied() != Some(ByteRole::LiveCode)
                            || !(is_ident_cont(bytes[ns - 1]) || bytes[ns - 1] == b'.');
                        prev_top_live_byte = Some(if is_num_dot { b'0' } else { b'.' });
                    } else {
                        prev_top_live_byte = Some(other);
                    }
                    prev_top_was_stmt_label_cand = false;
                    crossed_nl_since_top_live = false;
                }
                i += 1;
            }
        }
    }
    (fns, rec_aliases)
}

fn mask_non_live_code_to_spaces(src: &str, lang: SourceLang) -> String {
    let roles = classify_source_bytes_for_lang(src, lang);
    let raw = src.as_bytes();
    let bom_len = if raw.starts_with(&[0xEF, 0xBB, 0xBF]) {
        3usize
    } else {
        0usize
    };
    let mut masked = Vec::with_capacity(src.len());
    for (idx, &b) in raw.iter().enumerate() {
        if idx < bom_len {
            masked.push(b' ');
        } else if roles.get(idx).copied() == Some(ByteRole::LiveCode) || b == b'\n' {
            if matches!(b, b' ' | b'\t' | b'\r') {
                if masked.last().copied() != Some(b' ') {
                    masked.push(b' ');
                }
            } else {
                masked.push(b);
            }
        } else if masked.last().copied() != Some(b' ') {
            masked.push(b' ');
        }
    }
    String::from_utf8(masked).unwrap_or_default()
}

fn brace_depth_at_offset(code_only: &str, target_idx: usize) -> usize {
    let mut depth = 0usize;
    for &b in &code_only.as_bytes()[..target_idx.min(code_only.len())] {
        if b == b'{' {
            depth += 1;
        } else if b == b'}' {
            depth = depth.saturating_sub(1);
        }
    }
    depth
}

fn extract_live_fn_span_and_body_at_depth<'a>(
    code_only: &'a str,
    fn_open: &str,
    expected_depth: usize,
) -> Option<(usize, usize, &'a str)> {
    let bytes = code_only.as_bytes();
    let pat = fn_open.as_bytes();
    let mut pos = 0usize;
    while pos + pat.len() <= bytes.len() {
        let rel = code_only[pos..].find(fn_open)?;
        let idx = pos + rel;
        let imm_word_start_ok = idx == 0
            || !(bytes[idx - 1].is_ascii_alphanumeric()
                || bytes[idx - 1] == b'_'
                || bytes[idx - 1] == b':'
                || bytes[idx - 1] == b'.');
        let mut prev_non_ws = idx;
        while prev_non_ws > 0 && bytes[prev_non_ws - 1].is_ascii_whitespace() {
            prev_non_ws -= 1;
        }
        let no_qualified_or_member_pfx =
            prev_non_ws == 0 || !matches!(bytes[prev_non_ws - 1], b':' | b'.');
        let word_start_ok = imm_word_start_ok && no_qualified_or_member_pfx;
        if word_start_ok && brace_depth_at_offset(code_only, idx) == expected_depth {
            // Scan matching `)` and verify next non-whitespace token is `{` (definition, not `;` prototype!)
            let mut pdepth = usize::from(!fn_open.ends_with(')'));
            let mut k = idx + pat.len();
            while k < bytes.len() && pdepth > 0 {
                if bytes[k] == b'(' {
                    pdepth += 1;
                } else if bytes[k] == b')' {
                    pdepth -= 1;
                }
                k += 1;
            }
            while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if pdepth == 0 && k < bytes.len() && bytes[k] == b'{' {
                let body_start = k + 1;
                let mut bdepth = 1usize;
                let mut m = body_start;
                while m < bytes.len() && bdepth > 0 {
                    if bytes[m] == b'{' {
                        bdepth += 1;
                    } else if bytes[m] == b'}' {
                        bdepth -= 1;
                    }
                    m += 1;
                }
                if bdepth == 0 {
                    return Some((idx, m, &code_only[body_start..m - 1]));
                }
            }
        }
        pos = idx + pat.len();
    }
    None
}

fn extract_live_fn_body_at_depth<'a>(
    code_only: &'a str,
    fn_open: &str,
    expected_depth: usize,
) -> Option<&'a str> {
    extract_live_fn_span_and_body_at_depth(code_only, fn_open, expected_depth).map(|(_, _, b)| b)
}

fn contains_live_fn_definition_at_depth(
    code_only: &str,
    fn_open: &str,
    expected_depth: usize,
) -> bool {
    extract_live_fn_body_at_depth(code_only, fn_open, expected_depth).is_some()
}

fn contains_word_bounded(code_only: &str, needle: &str) -> bool {
    let bytes = code_only.as_bytes();
    let nbytes = needle.as_bytes();
    if nbytes.is_empty() {
        return false;
    }
    let check_right = nbytes
        .last()
        .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_');
    let mut pos = 0usize;
    while pos + nbytes.len() <= bytes.len() {
        let Some(rel) = code_only[pos..].find(needle) else {
            return false;
        };
        let idx = pos + rel;
        let end = idx + nbytes.len();
        let before_ok =
            idx == 0 || !(bytes[idx - 1].is_ascii_alphanumeric() || bytes[idx - 1] == b'_');
        let after_ok = !check_right
            || end == bytes.len()
            || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
        if before_ok && after_ok {
            return true;
        }
        pos = idx + 1;
    }
    false
}

fn extract_record_body_at_depth<'a>(
    code_only: &'a str,
    decl_prefix: &str,
    expected_depth: usize,
) -> Option<&'a str> {
    let bytes = code_only.as_bytes();
    let pat = decl_prefix.as_bytes();
    let mut pos = 0usize;
    while pos + pat.len() <= bytes.len() {
        let rel = code_only[pos..].find(decl_prefix)?;
        let idx = pos + rel;
        let before_ok =
            idx == 0 || !(bytes[idx - 1].is_ascii_alphanumeric() || bytes[idx - 1] == b'_');
        if before_ok && brace_depth_at_offset(code_only, idx) == expected_depth {
            let body_start = idx + pat.len();
            let mut depth = 1usize;
            let mut m = body_start;
            while m < bytes.len() && depth > 0 {
                if bytes[m] == b'{' {
                    depth += 1;
                } else if bytes[m] == b'}' {
                    depth -= 1;
                }
                m += 1;
            }
            if depth == 0 {
                return Some(&code_only[body_start..m - 1]);
            }
        }
        pos = idx + 1;
    }
    None
}

/// Reject dead-preprocessor conditional/macro directives (`#if 0`, `%:` digraphs, `??/` trigraphs,
/// `#if false`, `#define`, `#pragma`) and physical backslash-newline line splicing (`\\\n` / `\\\r\n`)
/// unconditionally across all byte roles in target source artifacts!
pub fn verify_no_rogue_preprocessor_or_splice(
    src: &str,
    _roles: &[ByteRole],
    lang: SourceLang,
) -> Result<(), String> {
    let bytes = src.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'\\' {
            let mut k = idx + 1;
            if lang == SourceLang::Cpp20 {
                while k < bytes.len() && matches!(bytes[k], b' ' | b'\t' | 0x0B | 0x0C) {
                    k += 1;
                }
            }
            if bytes.get(k) == Some(&b'\n')
                || (bytes.get(k) == Some(&b'\r') && bytes.get(k + 1) == Some(&b'\n'))
            {
                return Err(
                    "TargetLineSplicingForbidden: physical backslash-newline splice refused"
                        .to_string(),
                );
            }
        }
    }
    let masked = mask_non_live_code_to_spaces(src, lang);
    let mut saw_non_preproc_live_code = false;
    for (lno, line) in masked.lines().enumerate() {
        let lt = line.trim();
        if lang == SourceLang::Cpp20
            && (lt.contains("%:")
                || lt.contains("??")
                || lt.contains("<%")
                || lt.contains("%>")
                || lt.contains("<:")
                || lt.contains(":>"))
        {
            return Err(format!(
                "CppDigraphOrTrigraphPreprocessorForbidden at line {}: '{lt}'",
                lno + 1
            ));
        }
        if lt.contains('#') {
            match lang {
                SourceLang::CSharp13 => {
                    return Err(format!(
                        "CsharpPreprocessorForbidden at line {}: '{lt}'",
                        lno + 1
                    ));
                }
                SourceLang::Cpp20 => {
                    if saw_non_preproc_live_code {
                        return Err(format!(
                            "CppLateOrScopedPreprocessorForbidden at line {}: directives must precede all declarations",
                            lno + 1
                        ));
                    }
                    let allowed_include = lt
                        .strip_prefix("#include <")
                        .and_then(|s| s.strip_suffix('>'))
                        .is_some_and(|hdr| {
                            !hdr.is_empty()
                                && hdr.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        });
                    let allowed_fp_pragma = lt == "#pragma STDC FP_CONTRACT OFF";
                    if !allowed_include && !allowed_fp_pragma {
                        return Err(format!(
                            "CppRoguePreprocessorForbidden at line {}: '{lt}'",
                            lno + 1
                        ));
                    }
                }
                SourceLang::Js => {}
            }
        } else if !lt.is_empty() {
            saw_non_preproc_live_code = true;
        }
    }
    Ok(())
}

/// Verify independent `"The Net"` coverage floor: every top-level JS function & record alias
/// (including every expected `f_<field>` member) must appear as a real `LiveCode` target definition
/// in BOTH `cpp_live_body` and `cs_live_body`.
pub fn verify_outline_and_coverage_floor(
    orig_js: &str,
    js_roles: &[ByteRole],
    cpp_live_body: &str,
    cs_live_body: &str,
    skip_fault: bool,
) -> Result<(usize, usize), String> {
    verify_outline_and_coverage_floor_impl(
        orig_js,
        js_roles,
        cpp_live_body,
        cs_live_body,
        skip_fault,
        false,
    )
}

/// Verify `"The Net"` outline floor in the reverse `C++20 / C# 13 -> JS -> C++20 / C# 13` direction,
/// accounting for synthesized `RtCell_*` / `RtEnv_*` / `RtAnonRec_*` decompiler record prefixes.
pub fn verify_target_origin_outline_floor(
    decompiled_js: &str,
    js_roles: &[ByteRole],
    orig_cpp_body: &str,
    orig_cs_body: &str,
    skip_fault: bool,
) -> Result<(usize, usize), String> {
    verify_outline_and_coverage_floor_impl(
        decompiled_js,
        js_roles,
        orig_cpp_body,
        orig_cs_body,
        skip_fault,
        true,
    )
}

fn verify_outline_and_coverage_floor_impl(
    orig_js: &str,
    js_roles: &[ByteRole],
    cpp_live_body: &str,
    cs_live_body: &str,
    skip_fault: bool,
    allow_rt_unreserved_prefix: bool,
) -> Result<(usize, usize), String> {
    let (js_fns, js_recs) = extract_js_top_outline_with_fields(orig_js, js_roles);
    if skip_fault {
        return Ok((js_fns.len(), js_recs.len()));
    }
    if js_fns.is_empty() {
        return Err("CoverageFloorViolation: zero top-level functions in JS source".to_string());
    }
    if cpp_live_body.trim() == orig_js.trim() || cs_live_body.trim() == orig_js.trim() {
        return Err("IdentityConverterRejected: target body equals raw JS".to_string());
    }
    let cpp_roles = classify_source_bytes_for_lang(cpp_live_body, SourceLang::Cpp20);
    let cs_roles = classify_source_bytes_for_lang(cs_live_body, SourceLang::CSharp13);
    verify_no_rogue_preprocessor_or_splice(cpp_live_body, &cpp_roles, SourceLang::Cpp20)?;
    verify_no_rogue_preprocessor_or_splice(cs_live_body, &cs_roles, SourceLang::CSharp13)?;
    let cpp_code_only = mask_non_live_code_to_spaces(cpp_live_body, SourceLang::Cpp20);
    let cs_code_only = mask_non_live_code_to_spaces(cs_live_body, SourceLang::CSharp13);
    if !cpp_code_only
        .lines()
        .any(|l| l.trim() == "#pragma STDC FP_CONTRACT OFF")
    {
        return Err(
            "CppMissingFpContractOffPragma: '#pragma STDC FP_CONTRACT OFF' required at file scope before all declarations"
                .to_string(),
        );
    }
    let Some(cpp_entry_body) = extract_live_fn_body_at_depth(&cpp_code_only, "int main()", 0)
    else {
        return Err("CppOutlineMissingEntryMain: top-level 'int main() {' missing".to_string());
    };
    if !contains_word_bounded(cpp_entry_body, "fn_main(") {
        return Err(
            "CppOutlineDisconnectedEntryMain: 'int main()' does not invoke 'fn_main()'".to_string(),
        );
    }
    // `[R35-B-CRIT-03]` & `[R36-B-CRIT-02]`: Locate the unique non-generic top-level
    // `public static class <Prog> {` hosting zero-parameter `public static int Main()`,
    // forbid multiple `Main(` definitions across the C# translation unit, and require EVERY
    // `fn_<sym>(` method inside `<Prog>` to carry `public static ` on its own declaration header!
    let mut total_cs_main_defs = 0usize;
    {
        let mut mpos = 0usize;
        let mb = cs_code_only.as_bytes();
        while let Some(rel) = cs_code_only[mpos..].find("Main(") {
            let idx = mpos + rel;
            let word_ok = idx == 0 || !(mb[idx - 1].is_ascii_alphanumeric() || mb[idx - 1] == b'_');
            if word_ok {
                let mut pdepth = 1usize;
                let mut k = idx + "Main(".len();
                while k < mb.len() && pdepth > 0 {
                    if mb[k] == b'(' {
                        pdepth += 1;
                    } else if mb[k] == b')' {
                        pdepth -= 1;
                    }
                    k += 1;
                }
                while k < mb.len() && mb[k].is_ascii_whitespace() {
                    k += 1;
                }
                if pdepth == 0 && k < mb.len() && mb[k] == b'{' {
                    total_cs_main_defs += 1;
                }
            }
            mpos = idx + "Main(".len();
        }
    }
    if total_cs_main_defs != 1 {
        return Err(format!(
            "CsharpAmbiguousOrMissingEntryMain: expected exactly 1 'Main(...) {{' definition, found {total_cs_main_defs}"
        ));
    }
    let cs_prog_class_body = {
        let mut found_prog: Option<&str> = None;
        let mut scan_pos = 0usize;
        while let Some(rel) = cs_code_only[scan_pos..].find("public static class ") {
            let abs = scan_pos + rel;
            if brace_depth_at_offset(&cs_code_only, abs) == 0 {
                if let Some(b_rel) = cs_code_only[abs..].find('{') {
                    let header = &cs_code_only[abs..abs + b_rel + 1];
                    let hdr_inner = header["public static class ".len()..header.len() - 1].trim();
                    let valid_non_generic_cls = !hdr_inner.is_empty()
                        && hdr_inner
                            .bytes()
                            .all(|c| c.is_ascii_alphanumeric() || c == b'_');
                    if valid_non_generic_cls {
                        if let Some(cls_body) =
                            extract_record_body_at_depth(&cs_code_only, header, 0)
                        {
                            if extract_live_fn_body_at_depth(
                                cls_body,
                                "public static int Main()",
                                0,
                            )
                            .is_some()
                            {
                                found_prog = Some(cls_body);
                                break;
                            }
                        }
                    }
                }
            }
            scan_pos = abs + "public static class ".len();
        }
        found_prog
    };
    let Some(cs_prog_body) = cs_prog_class_body else {
        return Err(
            "CsharpOutlineMissingEntryMain: 'public static int Main() {' missing in non-generic public static class"
                .to_string(),
        );
    };
    let Some(cs_entry_body) =
        extract_live_fn_body_at_depth(cs_prog_body, "public static int Main()", 0)
    else {
        return Err(
            "CsharpOutlineMissingEntryMain: 'public static int Main() {' missing".to_string(),
        );
    };
    if !contains_word_bounded(cs_entry_body, "fn_main(") {
        return Err(
            "CsharpOutlineDisconnectedEntryMain: 'Main()' does not invoke 'fn_main()'".to_string(),
        );
    }
    let has_public_static_cs_method = |cls_body: &str, fn_open: &str| -> bool {
        let cb = cls_body.as_bytes();
        let mut pos = 0usize;
        while let Some(rel) = cls_body[pos..].find(fn_open) {
            let idx = pos + rel;
            let word_ok = idx == 0 || !(cb[idx - 1].is_ascii_alphanumeric() || cb[idx - 1] == b'_');
            if word_ok && brace_depth_at_offset(cls_body, idx) == 0 {
                let mut decl_start = idx;
                while decl_start > 0 && !matches!(cb[decl_start - 1], b'}' | b';' | b'{') {
                    decl_start -= 1;
                }
                let prefix = cls_body[decl_start..idx].trim();
                let mut pdepth = 1usize;
                let mut k = idx + fn_open.len();
                while k < cb.len() && pdepth > 0 {
                    if cb[k] == b'(' {
                        pdepth += 1;
                    } else if cb[k] == b')' {
                        pdepth -= 1;
                    }
                    k += 1;
                }
                while k < cb.len() && cb[k].is_ascii_whitespace() {
                    k += 1;
                }
                if pdepth == 0
                    && k < cb.len()
                    && cb[k] == b'{'
                    && prefix.starts_with("public static ")
                    && !prefix.contains("private")
                    && !prefix.contains("protected")
                    && !prefix.contains("internal")
                {
                    return true;
                }
            }
            pos = idx + fn_open.len();
        }
        false
    };
    for f in &js_fns {
        let sym = format!("fn_{}(", independent_sanitize_ident(f));
        if !contains_live_fn_definition_at_depth(&cpp_code_only, &sym, 0) {
            return Err(format!(
                "CppOutlineMissingFunction: expected top-level definition '{sym}...) {{' in live C++20 body"
            ));
        }
        if !has_public_static_cs_method(cs_prog_body, &sym) {
            return Err(format!(
                "CsharpOutlineMissingFunction: expected 'public static ... {sym}...) {{' in entry C# 13 class"
            ));
        }
    }
    let mut unique_recs: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    for (r, flds) in &js_recs {
        let entry = unique_recs.entry(r.clone()).or_default();
        for f in flds {
            if !entry.contains(f) {
                entry.push(f.clone());
            }
        }
    }
    for (r, flds) in &unique_recs {
        let alt_raw = if allow_rt_unreserved_prefix {
            r.strip_prefix("RtCell_")
                .map(|s| format!("Cell_{s}"))
                .or_else(|| r.strip_prefix("RtEnv_").map(|s| format!("Env_{s}")))
                .or_else(|| r.strip_prefix("RtAnonRec_").map(|s| format!("AnonRec_{s}")))
                .or_else(|| r.strip_prefix("RtRecOrd_").map(|s| format!("RecOrd_{s}")))
                .or_else(|| {
                    r.strip_prefix("RtCondPack_")
                        .map(|s| format!("CondPack_{s}"))
                })
                .or_else(|| r.strip_prefix("RtInternal_").map(|s| format!("__{s}")))
                .or_else(|| r.strip_prefix("RtRec_").map(str::to_string))
        } else {
            None
        };
        let srec = independent_sanitize_ident(r);
        let cpp_decl = format!("struct Rec_{srec} {{");
        let cs_decl = format!("public sealed class Rec_{srec} {{");
        let cpp_rec_opt =
            extract_record_body_at_depth(&cpp_code_only, &cpp_decl, 0).or_else(|| {
                alt_raw.as_ref().and_then(|ar| {
                    let sa = independent_sanitize_ident(ar);
                    extract_record_body_at_depth(&cpp_code_only, &format!("struct Rec_{sa} {{"), 0)
                })
            });
        let Some(cpp_rec_body) = cpp_rec_opt else {
            return Err(format!(
                "CppOutlineMissingRecord: expected top-level '{cpp_decl}' in live C++20 body"
            ));
        };
        let cs_rec_opt = extract_record_body_at_depth(&cs_code_only, &cs_decl, 0).or_else(|| {
            alt_raw.as_ref().and_then(|ar| {
                let sa = independent_sanitize_ident(ar);
                extract_record_body_at_depth(
                    &cs_code_only,
                    &format!("public sealed class Rec_{sa} {{"),
                    0,
                )
            })
        });
        let Some(cs_rec_body) = cs_rec_opt else {
            return Err(format!(
                "CsharpOutlineMissingRecord: expected top-level '{cs_decl}' in live C# 13 body"
            ));
        };
        // `[R33-B-CRIT-04]` #2 & `[R34-A-CRIT-03]`/`[R34-B-CRIT-02]`:
        // Check depth-0 `;`-terminated PUBLIC NON-STATIC INSTANCE member field declarations ONLY
        // (`paren_depth == 0 && brace_depth == 0`), rejecting constructor-parameter spoofing,
        // `private:` / `protected:` labels, `using` / `typedef` type aliases, `static` / `const` /
        // `constexpr` constants, `event` / `delegate`, and nested `struct` / `class` / `record` types!
        let has_depth0_member_field =
            |rec_body: &str, want_fld: &str, require_cs_public: bool| -> bool {
                let rb = rec_body.as_bytes();
                let mut pd = 0usize;
                let mut bd = 0usize;
                let mut seg_start = 0usize;
                let mut cur_cpp_access_public = true;
                for (idx, &ch) in rb.iter().enumerate() {
                    match ch {
                        b'(' => pd += 1,
                        b')' => pd = pd.saturating_sub(1),
                        b'{' => bd += 1,
                        b'}' => {
                            bd = bd.saturating_sub(1);
                            if pd == 0 && bd == 0 {
                                seg_start = idx + 1;
                            }
                        }
                        b':' if pd == 0 && bd == 0 => {
                            let prev_colon = idx > 0 && rb[idx - 1] == b':';
                            let next_colon = idx + 1 < rb.len() && rb[idx + 1] == b':';
                            if !prev_colon && !next_colon {
                                let label = rec_body[seg_start..idx].trim();
                                // Constructor member-initializer lists (`explicit Rec_Box(...) : f_x(p_x) {}`)
                                // contain `(`, whereas C++ access specifiers are bare `public` / `private` / `protected`!
                                if !label.contains('(') {
                                    seg_start = idx + 1;
                                    if matches!(label, "private" | "protected") {
                                        cur_cpp_access_public = false;
                                    } else if label == "public" {
                                        cur_cpp_access_public = true;
                                    } else {
                                        // Bit-field `int f_y : 4;` or invalid label — mark segment poisoned by keeping `:`!
                                        seg_start = idx;
                                    }
                                }
                            }
                        }
                        b';' if pd == 0 && bd == 0 => {
                            let decl = rec_body[seg_start..idx].trim();
                            seg_start = idx + 1;
                            if !cur_cpp_access_public || decl.contains('=') {
                                continue;
                            }
                            // `[R35-B-CRIT-03]`: Reject `const` anywhere in `decl` (including inside `<const T>`),
                            // and allow `(` / `)` inside `<...>` ONLY for `std::function<...>` (rejecting `std::type_identity_t<double()>`!)
                            if decl
                                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                                .any(|w| w == "const")
                            {
                                continue;
                            }
                            let type_trimmed =
                                decl.strip_prefix("public ").unwrap_or(decl).trim_start();
                            let allow_inner_parens = type_trimmed.starts_with("std::function<");
                            if !allow_inner_parens && decl.contains(['(', ')']) {
                                continue;
                            }
                            // Strip `<...>` generic type parameters before checking outer `() [] : , * & ~`
                            // so legitimate `std::function<double(double)> f_cb;` / `Func<double, double> f_cb;`
                            // pass while methods, function pointers, C arrays, bitfields, and expression-bodied
                            // properties (`=>`) are rejected!
                            let mut decl_outer = String::with_capacity(decl.len());
                            let mut ad = 0i32;
                            for ch_c in decl.chars() {
                                if ch_c == '<' {
                                    ad += 1;
                                } else if ch_c == '>' && ad > 0 {
                                    ad -= 1;
                                } else if ad == 0 {
                                    decl_outer.push(ch_c);
                                }
                            }
                            if ad != 0 {
                                continue;
                            }
                            let decl_outer_no_cc = decl_outer.replace("::", "__");
                            if decl_outer_no_cc
                                .contains(['(', ')', '[', ']', ':', ',', '*', '&', '~'])
                            {
                                continue;
                            }
                            let ws_toks: Vec<&str> = decl_outer.split_whitespace().collect();
                            let min_toks = if require_cs_public { 3 } else { 2 };
                            if ws_toks.len() < min_toks
                                || (require_cs_public && ws_toks[0] != "public")
                                || ws_toks.last().copied() != Some(want_fld)
                            {
                                continue;
                            }
                            // Check every outer identifier word before `want_fld` against non-instance/non-mutable keywords:
                            let prefix_s = &decl_outer[..decl_outer.len() - want_fld.len()];
                            let mut bad_kw = false;
                            let pb = prefix_s.as_bytes();
                            let mut wi = 0usize;
                            while wi < pb.len() {
                                if pb[wi].is_ascii_alphabetic() || pb[wi] == b'_' {
                                    let ws = wi;
                                    wi += 1;
                                    while wi < pb.len()
                                        && (pb[wi].is_ascii_alphanumeric() || pb[wi] == b'_')
                                    {
                                        wi += 1;
                                    }
                                    let w = &prefix_s[ws..wi];
                                    if matches!(
                                        w,
                                        "const"
                                            | "readonly"
                                            | "volatile"
                                            | "mutable"
                                            | "inline"
                                            | "thread_local"
                                            | "using"
                                            | "typedef"
                                            | "static"
                                            | "constexpr"
                                            | "consteval"
                                            | "constinit"
                                            | "extern"
                                            | "friend"
                                            | "typename"
                                            | "template"
                                            | "class"
                                            | "struct"
                                            | "enum"
                                            | "union"
                                            | "concept"
                                            | "record"
                                            | "interface"
                                            | "event"
                                            | "delegate"
                                            | "operator"
                                            | "abstract"
                                            | "virtual"
                                            | "override"
                                            | "private"
                                            | "protected"
                                            | "internal"
                                            | "new"
                                            | "sealed"
                                            | "unsafe"
                                            | "fixed"
                                            | "required"
                                    ) {
                                        bad_kw = true;
                                        break;
                                    }
                                } else {
                                    wi += 1;
                                }
                            }
                            if !bad_kw {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            };
        for fld in flds {
            let sfld = format!("f_{}", independent_sanitize_ident(fld));
            if !has_depth0_member_field(cpp_rec_body, &sfld, false) {
                return Err(format!(
                    "CppOutlineMissingRecordField: expected field '{sfld}' inside '{cpp_decl}'"
                ));
            }
            if !has_depth0_member_field(cs_rec_body, &sfld, true) {
                return Err(format!(
                    "CsharpOutlineMissingRecordField: expected field '{sfld}' inside '{cs_decl}'"
                ));
            }
        }
    }
    Ok((js_fns.len(), js_recs.len()))
}

const INDEPENDENT_CANONICAL_TOKEN_TABLE: &[&[u8]] = &[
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

fn is_pure_whitespace_or_comment_trivia(trivia: &[u8]) -> bool {
    let n = trivia.len();
    let mut i = 0usize;
    while i < n {
        if trivia[i].is_ascii_whitespace() {
            i += 1;
        } else if trivia[i] == b'/' && i + 1 < n && trivia[i + 1] == b'/' {
            i += 2;
            while i < n && trivia[i] != b'\n' && trivia[i] != b'\r' {
                i += 1;
            }
        } else if trivia[i] == b'/' && i + 1 < n && trivia[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(trivia[i] == b'*' && trivia[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 >= n {
                return false;
            }
            i += 2;
        } else {
            return false;
        }
    }
    true
}

fn step_and_verify_trivia_slice<'a>(
    input: &'a [u8],
    skip_canonical_varint_fault: bool,
    crlf_mode: bool,
    enforce_source_match: bool,
    post_bom: &[u8],
    pos: &mut usize,
) -> Result<&'a [u8], String> {
    let Some((&tag, r)) = input.split_first() else {
        return Err("TruncatedTriviaTag".to_string());
    };
    let nl: &[u8] = if crlf_mode { b"\r\n" } else { b"\n" };
    let mut scratch = [0u8; 10];
    let (exp_slice, rest): (&[u8], &'a [u8]) = match tag {
        0x00 => (&[], r),
        0x01 => (b" ", r),
        0x02 => (nl, r),
        0x03 => {
            scratch[..nl.len()].copy_from_slice(nl);
            scratch[nl.len()..nl.len() + 4].copy_from_slice(b"    ");
            (&scratch[..nl.len() + 4], r)
        }
        0x04 => {
            scratch[..nl.len()].copy_from_slice(nl);
            scratch[nl.len()..nl.len() + 8].copy_from_slice(b"        ");
            (&scratch[..nl.len() + 8], r)
        }
        0xFF => {
            let (raw, r2) = decode_framed_bytes(r, skip_canonical_varint_fault)?;
            if enforce_source_match && !is_pure_whitespace_or_comment_trivia(raw) {
                return Err("NonTriviaLiveBytesInTriviaFrame".to_string());
            }
            (raw, r2)
        }
        other => return Err(format!("InvalidTriviaTag: 0x{other:02x}")),
    };
    if enforce_source_match {
        if *pos + exp_slice.len() > post_bom.len()
            || &post_bom[*pos..*pos + exp_slice.len()] != exp_slice
        {
            return Err("Bjr1TriviaMismatchAgainstSource".to_string());
        }
        *pos += exp_slice.len();
    }
    Ok(rest)
}

fn scan_expected_pool_token_len(
    rem: &[u8],
    op: u8,
    expected_target: &str,
) -> Result<usize, String> {
    let Some(&b0) = rem.first() else {
        return Err("Bjr1PoolTokenAtUnexpectedEof".to_string());
    };
    let is_js = matches!(expected_target, "cpp20" | "csharp13");
    let is_cpp = expected_target == "origin-cpp20";
    let is_cs = expected_target == "origin-csharp13";
    match op {
        0x80 => {
            if !(b0.is_ascii_alphabetic() || b0 == b'_' || (is_js && b0 == b'$')) {
                return Err("Bjr1IdentPoolRefNonIdentAtCursor".to_string());
            }
            let mut i = 1usize;
            while i < rem.len()
                && (rem[i].is_ascii_alphanumeric() || rem[i] == b'_' || (is_js && rem[i] == b'$'))
            {
                i += 1;
            }
            Ok(i)
        }
        0x81 => {
            if !b0.is_ascii_digit() {
                return Err("Bjr1NumPoolRefNonDigitAtCursor".to_string());
            }
            let mut i = 1usize;
            if !is_js && b0 == b'0' && i < rem.len() && matches!(rem[i], b'x' | b'X' | b'b' | b'B')
            {
                i += 1;
                while i < rem.len()
                    && (rem[i].is_ascii_hexdigit()
                        || (is_cpp
                            && rem[i] == b'\''
                            && i + 1 < rem.len()
                            && rem[i + 1].is_ascii_hexdigit()))
                {
                    i += 1;
                }
            } else {
                while i < rem.len()
                    && (rem[i].is_ascii_digit()
                        || (is_cpp
                            && rem[i] == b'\''
                            && i + 1 < rem.len()
                            && rem[i + 1].is_ascii_digit()))
                {
                    i += 1;
                }
                if i + 1 < rem.len() && rem[i] == b'.' && rem[i + 1].is_ascii_digit() {
                    i += 1;
                    while i < rem.len()
                        && (rem[i].is_ascii_digit()
                            || (is_cpp
                                && rem[i] == b'\''
                                && i + 1 < rem.len()
                                && rem[i + 1].is_ascii_digit()))
                    {
                        i += 1;
                    }
                }
                if i < rem.len() && matches!(rem[i], b'e' | b'E') {
                    i += 1;
                    if i < rem.len() && matches!(rem[i], b'+' | b'-') {
                        i += 1;
                    }
                    while i < rem.len()
                        && (rem[i].is_ascii_digit()
                            || (is_cpp
                                && rem[i] == b'\''
                                && i + 1 < rem.len()
                                && rem[i + 1].is_ascii_digit()))
                    {
                        i += 1;
                    }
                }
            }
            if !is_js {
                while i < rem.len()
                    && matches!(
                        rem[i],
                        b'u' | b'U' | b'l' | b'L' | b'f' | b'F' | b'd' | b'D' | b'm' | b'M'
                    )
                {
                    i += 1;
                }
            }
            Ok(i)
        }
        0x82 => {
            if is_cs && (rem.starts_with(b"\"\"\"") || rem.starts_with(b"$\"\"\"")) {
                let mut i = usize::from(rem[0] == b'$');
                let mut q = 0usize;
                while i < rem.len() && rem[i] == b'"' {
                    q += 1;
                    i += 1;
                }
                let closing = vec![b'"'; q];
                while i + q <= rem.len() {
                    if &rem[i..i + q] == closing.as_slice() {
                        return Ok(i + q);
                    }
                    i += 1;
                }
                Err("UnterminatedCsRawStrAtPoolCursor".to_string())
            } else if is_cs
                && (rem.starts_with(b"@\"") || rem.starts_with(b"@$\"") || rem.starts_with(b"$@\""))
            {
                let mut i = if rem.starts_with(b"@\"") {
                    2usize
                } else {
                    3usize
                };
                loop {
                    if i >= rem.len() {
                        return Err("UnterminatedCsVerbatimStrAtPoolCursor".to_string());
                    }
                    if rem[i] == b'"' {
                        if i + 1 < rem.len() && rem[i + 1] == b'"' {
                            i += 2;
                        } else {
                            return Ok(i + 1);
                        }
                    } else {
                        i += 1;
                    }
                }
            } else if is_cpp && rem.starts_with(b"R\"") {
                let mut i = 2usize;
                let dstart = i;
                while i < rem.len() && !matches!(rem[i], b'(' | b'\n' | b'\r' | b' ') {
                    i += 1;
                }
                if i >= rem.len() || rem[i] != b'(' {
                    return Err("MalformedCppRawStrAtPoolCursor".to_string());
                }
                let delim = &rem[dstart..i];
                i += 1;
                let mut end_seq = Vec::with_capacity(delim.len() + 2);
                end_seq.push(b')');
                end_seq.extend_from_slice(delim);
                end_seq.push(b'"');
                while i + end_seq.len() <= rem.len() {
                    if &rem[i..i + end_seq.len()] == end_seq.as_slice() {
                        return Ok(i + end_seq.len());
                    }
                    i += 1;
                }
                Err("UnterminatedCppRawStrAtPoolCursor".to_string())
            } else if matches!(b0, b'"' | b'\'') || (is_js && b0 == b'`') {
                let q = b0;
                let mut i = 1usize;
                while i < rem.len() && rem[i] != q {
                    if q != b'`' && (rem[i] == b'\n' || rem[i] == b'\r') {
                        return Err("UnescapedNewlineInQuotedStrAtPoolCursor".to_string());
                    }
                    if rem[i] == b'\\' {
                        if i + 1 >= rem.len() {
                            return Err("UnterminatedQuotedStrAtPoolCursor".to_string());
                        }
                        if is_js && rem[i + 1] == b'\r' && i + 2 < rem.len() && rem[i + 2] == b'\n'
                        {
                            i += 3;
                        } else {
                            i += 2;
                        }
                    } else {
                        i += 1;
                    }
                }
                if i >= rem.len() {
                    return Err("UnterminatedQuotedStrAtPoolCursor".to_string());
                }
                Ok(i + 1)
            } else {
                Err("Bjr1StrPoolRefNonStringAtCursor".to_string())
            }
        }
        _ => Err("InvalidPoolRefOpcode".to_string()),
    }
}

fn scan_maximal_source_token_len(rem: &[u8], expected_target: &str) -> Result<usize, String> {
    if rem.is_empty()
        || rem[0].is_ascii_whitespace()
        || rem.starts_with(b"//")
        || rem.starts_with(b"/*")
    {
        return Err("Bjr1RawFramedContainsTriviaOrEmpty".to_string());
    }
    let b0 = rem[0];
    let is_js = matches!(expected_target, "cpp20" | "csharp13");
    if let Ok(n) = scan_expected_pool_token_len(rem, 0x82, expected_target) {
        return Ok(n);
    }
    if b0.is_ascii_digit() {
        return scan_expected_pool_token_len(rem, 0x81, expected_target);
    }
    if b0.is_ascii_alphabetic() || b0 == b'_' || (is_js && b0 == b'$') {
        return scan_expected_pool_token_len(rem, 0x80, expected_target);
    }
    if is_js {
        if rem.len() >= 3 && matches!(&rem[..3], b"===" | b"!==" | b">>>") {
            return Ok(3);
        }
        if rem.len() >= 2
            && matches!(
                &rem[..2],
                b"=>" | b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||" | b"<<" | b">>"
            )
        {
            return Ok(2);
        }
    } else if rem.len() >= 2
        && matches!(
            &rem[..2],
            b"::" | b"->" | b"=>" | b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||" | b"<<" | b">>"
        )
    {
        return Ok(2);
    }
    if b0 < 0x80 {
        return Ok(1);
    }
    let s = std::str::from_utf8(rem).map_err(|_| "Bjr1InvalidUtf8AtTokenCursor".to_string())?;
    Ok(s.chars().next().map_or(1, char::len_utf8))
}

fn tokenize_live_code_atoms(code_only: &str) -> Vec<&str> {
    let bytes = code_only.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut toks = Vec::new();
    while i < n {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$' {
            let start = i;
            i += 1;
            while i < n
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
            }
            toks.push(&code_only[start..i]);
        } else if i + 1 < n && matches!(&bytes[i..i + 2], b"::" | b"<<" | b">>" | b"->") {
            toks.push(&code_only[i..i + 2]);
            i += 2;
        } else {
            let ch_len = code_only[i..].chars().next().map_or(1, char::len_utf8);
            toks.push(&code_only[i..i + ch_len]);
            i += ch_len;
        }
    }
    toks
}

const CPP_HOST_IO_ATOMS: &[&str] = &[
    "cout", "cerr", "clog", "wcout", "wcerr", "wclog", "printf", "fprintf", "vprintf", "vfprintf",
    "dprintf", "puts", "fputs", "putchar", "putc", "fputc", "fwrite", "perror", "write", "syscall",
    "stdout", "stderr", "fopen", "ofstream", "fstream",
];

fn cpp_tokens_use_host_io(toks: &[&str]) -> Result<bool, String> {
    for (idx, &t) in toks.iter().enumerate() {
        if t == "using" && toks.get(idx + 1) == Some(&"namespace") {
            return Err(
                "CppUsingNamespaceDirectiveForbidden: `using namespace` refused".to_string(),
            );
        }
        if t == "namespace" && toks.get(idx + 2) == Some(&"=") {
            return Err("CppNamespaceAliasForbidden: `namespace <alias> =` refused".to_string());
        }
        if CPP_HOST_IO_ATOMS.contains(&t) {
            let prev = if idx > 0 { toks[idx - 1] } else { "" };
            if prev != "." && prev != "->" {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn cs_tokens_use_host_io(toks: &[&str]) -> Result<bool, String> {
    for (idx, &t) in toks.iter().enumerate() {
        if t == "using" && toks.get(idx + 1) == Some(&"static") {
            return Err("CsharpUsingStaticDirectiveForbidden: `using static` refused".to_string());
        }
        if t == "using" && toks.get(idx + 2) == Some(&"=") {
            return Err("CsharpUsingAliasForbidden: `using <Alias> =` refused".to_string());
        }
        let prev = if idx > 0 { toks[idx - 1] } else { "" };
        // `[R39-B-HIGH-01]`: All emitted C# record fields are `f_<sanitized>`, never `.Console`,
        // so EVERY `Console` token (including `System.Console` and `global::System.Console`) is host I/O!
        if t == "Console" {
            return Ok(true);
        }
        if (t == "IO" && prev == ".")
            || matches!(
                t,
                "StreamWriter"
                    | "FileStream"
                    | "File"
                    | "Directory"
                    | "Environment"
                    | "Process"
                    | "Diagnostics"
            )
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn js_tokens_use_console_log(toks: &[&str]) -> bool {
    for (idx, &t) in toks.iter().enumerate() {
        let prev = if idx > 0 { toks[idx - 1] } else { "" };
        if t == "console"
            && prev != "."
            && toks.get(idx + 1) == Some(&".")
            && toks.get(idx + 2) == Some(&"log")
        {
            return true;
        }
    }
    false
}

fn excise_one_span_returning_body<'a>(
    code_only: &'a str,
    fn_open: &str,
    expected_depth: usize,
) -> (String, Option<&'a str>) {
    if let Some((start, end, body)) =
        extract_live_fn_span_and_body_at_depth(code_only, fn_open, expected_depth)
    {
        let mut out = String::with_capacity(code_only.len());
        out.push_str(&code_only[..start]);
        out.push(' ');
        out.push_str(&code_only[end..]);
        (out, Some(body))
    } else {
        (code_only.to_string(), None)
    }
}

fn excise_cpp_runtime_and_entry_io(code_only: &str) -> Result<String, String> {
    let (s1, main_body_opt) = excise_one_span_returning_body(code_only, "int main()", 0);
    if let Some(mb) = main_body_opt {
        let mtoks = tokenize_live_code_atoms(mb);
        let mut cout_cnt = 0usize;
        for (idx, &t) in mtoks.iter().enumerate() {
            let prev = if idx > 0 { mtoks[idx - 1] } else { "" };
            if CPP_HOST_IO_ATOMS.contains(&t) && prev != "." && prev != "->" {
                if t == "cout" && prev == "::" && idx >= 2 && mtoks[idx - 2] == "std" {
                    cout_cnt += 1;
                } else {
                    return Err(format!(
                        "CppUnauthorizedHostIoInEntryMain: `{t}` inside `int main()` refused"
                    ));
                }
            }
        }
        if cout_cnt > 1 {
            return Err("CppMultipleCoutInEntryMainForbidden".to_string());
        }
    }
    let (s2, ag_opt) = excise_one_span_returning_body(&s1, "static inline T js_arr_get(", 0);
    let (s3, as_opt) = excise_one_span_returning_body(&s2, "static inline void js_arr_set(", 0);
    for rb in [ag_opt, as_opt].into_iter().flatten() {
        let rtoks = tokenize_live_code_atoms(rb);
        let mut cerr_cnt = 0usize;
        for (idx, &t) in rtoks.iter().enumerate() {
            let prev = if idx > 0 { rtoks[idx - 1] } else { "" };
            if CPP_HOST_IO_ATOMS.contains(&t) && prev != "." && prev != "->" {
                if t == "cerr" && prev == "::" && idx >= 2 && rtoks[idx - 2] == "std" {
                    cerr_cnt += 1;
                } else {
                    return Err(format!(
                        "CppUnauthorizedHostIoInRuntimeTrap: `{t}` inside runtime bounds helper refused"
                    ));
                }
            }
        }
        if cerr_cnt > 2 {
            return Err("CppExcessiveCerrInRuntimeTrapForbidden".to_string());
        }
    }
    Ok(s3)
}

fn excise_cs_runtime_and_entry_io(code_only: &str) -> Result<String, String> {
    let (s1, main_body_opt) =
        excise_one_span_returning_body(code_only, "public static int Main()", 1);
    if let Some(mb) = main_body_opt {
        let mtoks = tokenize_live_code_atoms(mb);
        let mut console_cnt = 0usize;
        for (idx, &t) in mtoks.iter().enumerate() {
            let prev = if idx > 0 { mtoks[idx - 1] } else { "" };
            if t == "Console" {
                if mtoks.get(idx + 1) == Some(&".") && mtoks.get(idx + 2) == Some(&"WriteLine") {
                    console_cnt += 1;
                } else {
                    return Err(
                        "CsharpUnauthorizedConsoleCallInEntryMain: non-WriteLine `Console` in `Main()` refused"
                            .to_string(),
                    );
                }
            } else if (t == "IO" && prev == ".")
                || matches!(
                    t,
                    "StreamWriter"
                        | "FileStream"
                        | "File"
                        | "Directory"
                        | "Environment"
                        | "Process"
                        | "Diagnostics"
                )
            {
                return Err("CsharpUnauthorizedSystemIoInEntryMain".to_string());
            }
        }
        if console_cnt > 1 {
            return Err("CsharpMultipleWriteLineInEntryMainForbidden".to_string());
        }
    }
    let (s2, ag_opt) = excise_one_span_returning_body(&s1, "public static T ArrGet<T>(", 1);
    let (s3, as_opt) = excise_one_span_returning_body(&s2, "public static void ArrSet<T>(", 1);
    for rb in [ag_opt, as_opt].into_iter().flatten() {
        let rtoks = tokenize_live_code_atoms(rb);
        let mut err_cnt = 0usize;
        let mut exit_cnt = 0usize;
        for (idx, &t) in rtoks.iter().enumerate() {
            let prev = if idx > 0 { rtoks[idx - 1] } else { "" };
            if t == "Console" {
                if m_eq_err_writeline(&rtoks, idx) {
                    err_cnt += 1;
                } else {
                    return Err(
                        "CsharpUnauthorizedConsoleInRuntimeTrap: only `Console.Error.WriteLine` allowed in `ArrGet`/`ArrSet`"
                            .to_string(),
                    );
                }
            } else if t == "Environment" {
                if rtoks.get(idx + 1) == Some(&".") && rtoks.get(idx + 2) == Some(&"Exit") {
                    exit_cnt += 1;
                } else {
                    return Err("CsharpUnauthorizedEnvironmentInRuntimeTrap".to_string());
                }
            } else if (t == "IO" && prev == ".")
                || matches!(
                    t,
                    "StreamWriter"
                        | "FileStream"
                        | "File"
                        | "Directory"
                        | "Process"
                        | "Diagnostics"
                )
            {
                return Err("CsharpUnauthorizedSystemIoInRuntimeTrap".to_string());
            }
        }
        if err_cnt > 2 || exit_cnt > 2 {
            return Err("CsharpExcessiveErrorWriteLineInRuntimeTrap".to_string());
        }
    }
    Ok(s3)
}

fn m_eq_err_writeline(toks: &[&str], idx: usize) -> bool {
    toks.get(idx + 1) == Some(&".")
        && toks.get(idx + 2) == Some(&"Error")
        && toks.get(idx + 3) == Some(&".")
        && toks.get(idx + 4) == Some(&"WriteLine")
}

/// Verify bidirectional 3-way host-print (`host.console.log`) axiom accuracy against live JS, C++20, and C# 13 (`[R37-B-CRIT-03]`, `[R38-B-HIGH-01]`).
pub fn verify_declared_axioms_against_live_code(
    orig_js: &str,
    cpp_live_body: &str,
    cs_live_body: &str,
    cpp_axioms: &[String],
    cs_axioms: &[String],
) -> Result<(), String> {
    if cpp_axioms != cs_axioms {
        return Err(format!(
            "CrossTargetDeclaredAxiomsMismatch: cpp={cpp_axioms:?} != cs={cs_axioms:?}"
        ));
    }
    let js_code = mask_non_live_code_to_spaces(orig_js, SourceLang::Js);
    let cpp_code = mask_non_live_code_to_spaces(cpp_live_body, SourceLang::Cpp20);
    let cs_code = mask_non_live_code_to_spaces(cs_live_body, SourceLang::CSharp13);
    let cpp_no_main = excise_cpp_runtime_and_entry_io(&cpp_code)?;
    let cs_no_main = excise_cs_runtime_and_entry_io(&cs_code)?;
    let js_uses_print = js_tokens_use_console_log(&tokenize_live_code_atoms(&js_code));
    let cpp_uses_print = cpp_tokens_use_host_io(&tokenize_live_code_atoms(&cpp_no_main))?;
    let cs_uses_print = cs_tokens_use_host_io(&tokenize_live_code_atoms(&cs_no_main))?;
    if cpp_uses_print != cs_uses_print || (cpp_uses_print && !js_uses_print) {
        return Err(format!(
            "CrossTargetHostIoParityMismatch: js={js_uses_print}, cpp={cpp_uses_print}, cs={cs_uses_print}"
        ));
    }
    let expected: &[&str] = if cpp_uses_print {
        &["host.console.log"]
    } else {
        &[]
    };
    let actual_strs: Vec<&str> = cpp_axioms.iter().map(String::as_str).collect();
    if actual_strs.as_slice() != expected {
        return Err(format!(
            "DeclaredAxiomsBodyMismatch: footer declared {cpp_axioms:?}, but live target I/O requires {expected:?}"
        ));
    }
    Ok(())
}

/// Verify 4-way `declared_axioms` accuracy on target-origin coupled JS (`origin-cpp20` & `origin-csharp13`).
pub fn verify_target_origin_declared_axioms(
    orig_cpp_body: &str,
    orig_cs_body: &str,
    js_from_cpp_live: &str,
    js_from_cs_live: &str,
    cpp_axioms: &[String],
    cs_axioms: &[String],
) -> Result<(), String> {
    if cpp_axioms != cs_axioms {
        return Err(format!(
            "TargetOriginDeclaredAxiomsMismatch: origin-cpp20={cpp_axioms:?} != origin-csharp13={cs_axioms:?}"
        ));
    }
    let cpp_code = mask_non_live_code_to_spaces(orig_cpp_body, SourceLang::Cpp20);
    let cs_code = mask_non_live_code_to_spaces(orig_cs_body, SourceLang::CSharp13);
    let cpp_no_main = excise_cpp_runtime_and_entry_io(&cpp_code)?;
    let cs_no_main = excise_cs_runtime_and_entry_io(&cs_code)?;
    let cpp_uses_print = cpp_tokens_use_host_io(&tokenize_live_code_atoms(&cpp_no_main))?;
    let cs_uses_print = cs_tokens_use_host_io(&tokenize_live_code_atoms(&cs_no_main))?;
    let js_cpp_code = mask_non_live_code_to_spaces(js_from_cpp_live, SourceLang::Js);
    let js_cs_code = mask_non_live_code_to_spaces(js_from_cs_live, SourceLang::Js);
    let js_cpp_uses_print = js_tokens_use_console_log(&tokenize_live_code_atoms(&js_cpp_code));
    let js_cs_uses_print = js_tokens_use_console_log(&tokenize_live_code_atoms(&js_cs_code));
    if !(cpp_uses_print == cs_uses_print
        && cpp_uses_print == js_cpp_uses_print
        && js_cpp_uses_print == js_cs_uses_print)
    {
        return Err(format!(
            "TargetOriginHostIoParityMismatch: cpp={cpp_uses_print}, cs={cs_uses_print}, js_cpp={js_cpp_uses_print}, js_cs={js_cs_uses_print}"
        ));
    }
    let expected: &[&str] = if js_cpp_uses_print {
        &["host.console.log"]
    } else {
        &[]
    };
    let actual_strs: Vec<&str> = cpp_axioms.iter().map(String::as_str).collect();
    if actual_strs.as_slice() != expected {
        return Err(format!(
            "TargetOriginDeclaredAxiomsBodyMismatch: footer declared {cpp_axioms:?}, live code requires {expected:?}"
        ));
    }
    Ok(())
}

/// Independently audit a `BJR1` `compact.rt` binary payload + verify its `RoundtripSealInputs` SHA-256.
#[allow(clippy::too_many_arguments)]
pub fn verify_compact_payload_and_seal(
    orig_js_bytes: &[u8],
    env: &ParsedFooterEnvelope,
    expected_target: &str,
    skip_canonical_varint_fault: bool,
    skip_seal_fault: bool,
    skip_eol_bom_fault: bool,
) -> Result<IndependentOutlineCensus, String> {
    if env.target_lang != expected_target {
        return Err(format!(
            "TargetLangMismatch: expected '{expected_target}', found '{}'",
            env.target_lang
        ));
    }
    let expected_magic: &[u8; 4] = match expected_target {
        "cpp20" | "csharp13" => b"BJR1",
        "origin-cpp20" => b"BJC1",
        "origin-csharp13" => b"BJN1",
        other => return Err(format!("UnsupportedExpectedTarget: '{other}'")),
    };
    let bytes = env.payload_bytes.as_slice();
    if bytes.len() < 5 || &bytes[0..4] != expected_magic {
        return Err(format!(
            "InvalidPayloadMagic: expected '{}'",
            std::str::from_utf8(expected_magic).unwrap_or("????")
        ));
    }
    let flags = bytes[4];
    if (flags & !0x03) != 0 {
        return Err(format!("ReservedPayloadFlagsSet: 0x{flags:02x}"));
    }
    let crlf_mode = (flags & 0x01) != 0;
    let has_bom = (flags & 0x02) != 0;

    let actual_has_bom = orig_js_bytes.starts_with(&[0xEF, 0xBB, 0xBF]);
    let post_bom = if actual_has_bom {
        &orig_js_bytes[3..]
    } else {
        orig_js_bytes
    };
    let actual_has_crlf = post_bom.windows(2).any(|w| w == b"\r\n");
    let actual_has_bare_lf = post_bom
        .iter()
        .enumerate()
        .any(|(idx, &b)| b == b'\n' && (idx == 0 || post_bom[idx - 1] != b'\r'));
    let expected_crlf_mode = actual_has_crlf && !actual_has_bare_lf;

    if !skip_eol_bom_fault {
        if has_bom != actual_has_bom {
            return Err(format!(
                "BomFlagMismatch: payload has_bom={has_bom}, actual={actual_has_bom}"
            ));
        }
        if crlf_mode != expected_crlf_mode {
            return Err(format!(
                "EolModeMismatch: payload crlf_mode={crlf_mode}, expected={expected_crlf_mode}"
            ));
        }
    }

    let mut cur = &bytes[5..];
    let (ax_count, rest) = decode_compact_u32(cur, skip_canonical_varint_fault)?;
    cur = rest;
    let mut declared_axioms: Vec<String> = Vec::with_capacity(ax_count as usize);
    for _ in 0..ax_count {
        let (ax_b, r) = decode_framed_bytes(cur, skip_canonical_varint_fault)?;
        let ax_s = std::str::from_utf8(ax_b)
            .map_err(|_| "InvalidUtf8InAxiom".to_string())?
            .to_string();
        if let Some(prev) = declared_axioms.last() {
            if prev >= &ax_s {
                return Err(format!(
                    "NonCanonicalAxiomList: '{prev}' >= '{ax_s}' (must be strictly sorted unique)"
                ));
            }
        }
        if !skip_seal_fault && ax_s != "host.console.log" {
            return Err(format!(
                "UnallowlistedForeignAxiom: '{ax_s}' is outside canonical host allowlist ['host.console.log']"
            ));
        }
        declared_axioms.push(ax_s);
        cur = r;
    }

    let (tok_count, rest) = decode_compact_u32(cur, skip_canonical_varint_fault)?;
    cur = rest;

    let enforce_partition = !skip_seal_fault && !skip_eol_bom_fault;
    let mut mir_pool_ref_tokens = 0usize;
    let mut src_cursor = 0usize;
    let mut pool_bindings: std::collections::BTreeMap<(u8, u32), Vec<u8>> =
        std::collections::BTreeMap::new();
    for _ in 0..tok_count {
        cur = step_and_verify_trivia_slice(
            cur,
            skip_canonical_varint_fault,
            crlf_mode,
            enforce_partition,
            post_bom,
            &mut src_cursor,
        )?;
        let Some((&op, r)) = cur.split_first() else {
            return Err("TruncatedTokenOp".to_string());
        };
        let max_tok_len = if enforce_partition {
            scan_maximal_source_token_len(&post_bom[src_cursor..], expected_target)?
        } else {
            0usize
        };
        cur = match op {
            0x01..=0x2F => {
                if enforce_partition {
                    let kw = INDEPENDENT_CANONICAL_TOKEN_TABLE[(op - 1) as usize];
                    if kw.len() != max_tok_len
                        || src_cursor + kw.len() > post_bom.len()
                        || &post_bom[src_cursor..src_cursor + kw.len()] != kw
                    {
                        return Err("Bjr1CanonicalKeywordMismatchAgainstSource".to_string());
                    }
                    src_cursor += kw.len();
                }
                r
            }
            0x80..=0x82 => {
                mir_pool_ref_tokens += 1;
                let (pool_idx, r2) = decode_compact_u32(r, skip_canonical_varint_fault)?;
                if enforce_partition {
                    let max_pool_bound = orig_js_bytes.len().saturating_add(env.live_body.len());
                    if (pool_idx as usize) > max_pool_bound {
                        return Err(format!(
                            "Bjr1PoolIndexOutOfLiveBounds: pool_idx={pool_idx} exceeds source+live bound={max_pool_bound} bytes",
                        ));
                    }
                    let tlen =
                        scan_expected_pool_token_len(&post_bom[src_cursor..], op, expected_target)?;
                    if tlen != max_tok_len {
                        return Err("Bjr1PoolTokenNotMaximalMunch".to_string());
                    }
                    let tok_slice = &post_bom[src_cursor..src_cursor + tlen];
                    if let Some(prev) = pool_bindings.get(&(op, pool_idx)) {
                        if prev.as_slice() != tok_slice {
                            return Err("Bjr1InconsistentPoolIndexBinding".to_string());
                        }
                    } else {
                        pool_bindings.insert((op, pool_idx), tok_slice.to_vec());
                    }
                    src_cursor += tlen;
                }
                r2
            }
            0x90 => {
                let (raw_tok, r2) = decode_framed_bytes(r, skip_canonical_varint_fault)?;
                if enforce_partition {
                    if raw_tok.is_empty()
                        || src_cursor + raw_tok.len() > post_bom.len()
                        || &post_bom[src_cursor..src_cursor + raw_tok.len()] != raw_tok
                    {
                        return Err("Bjr1RawTokenMismatchAgainstOrigJs".to_string());
                    }
                    if raw_tok.len() != max_tok_len {
                        return Err(
                            "Bjr1MultiOrSubTokenRawFramedForbidden: 0x90 must match exact maximal-munch token"
                                .to_string(),
                        );
                    }
                    if INDEPENDENT_CANONICAL_TOKEN_TABLE.contains(&raw_tok) {
                        return Err(
                            "Bjr1NonCanonicalRawFramedKeyword: canonical keyword/punctuator must use 0x01..=0x2F"
                                .to_string(),
                        );
                    }
                    src_cursor += raw_tok.len();
                }
                r2
            }
            other => return Err(format!("UnknownTokenOpcode: 0x{other:02x}")),
        };
    }

    // Trailing trivia frame + strict payload AND source EOF partition check (`[R36-B-CRIT-05]`)
    cur = step_and_verify_trivia_slice(
        cur,
        skip_canonical_varint_fault,
        crlf_mode,
        enforce_partition,
        post_bom,
        &mut src_cursor,
    )?;
    if !cur.is_empty() {
        return Err(format!(
            "TrailingUnconsumedPayloadBytes: {} extra bytes",
            cur.len()
        ));
    }
    if enforce_partition && src_cursor != post_bom.len() {
        return Err(format!(
            "Bjr1IncompleteSourcePartition: payload covered {src_cursor} of {} post-BOM bytes",
            post_bom.len()
        ));
    }
    if enforce_partition {
        for pool_op in [0x80u8, 0x81u8, 0x82u8] {
            let mut prev_slice: Option<&[u8]> = None;
            for (&(bop, _), bslice) in &pool_bindings {
                if bop == pool_op {
                    if let Some(ps) = prev_slice {
                        if ps >= bslice.as_slice() {
                            return Err(
                                "Bjr1NonMonotonicOrDuplicatePoolBinding: pool indices must strictly preserve BTreeSet lexicographic order"
                                    .to_string(),
                            );
                        }
                    }
                    prev_slice = Some(bslice.as_slice());
                }
            }
        }
    }
    if tok_count > 0 && mir_pool_ref_tokens == 0 {
        return Err(
            "ZeroMirPoolCouplingRejected: CST payload referenced 0 MIR pool symbols".to_string(),
        );
    }

    if !skip_seal_fault {
        let seal_inputs = RoundtripSealInputs {
            js_sha256: sha256_bytes(orig_js_bytes),
            live_target_sha256: sha256_bytes(env.live_body.as_bytes()),
            payload_sha256: sha256_bytes(&env.payload_bytes),
            target_lang: env.target_lang.clone(),
            opt_tier: env.opt_tier.clone(),
            allowed_axioms: declared_axioms.clone(),
            crlf_mode,
            has_bom,
            validator_logic_version: 2,
        };
        seal_inputs.verify_seal(&env.seal_bytes)?;
    }

    Ok(IndependentOutlineCensus {
        js_functions: 0,
        js_record_aliases: 0,
        cst_tokens_verified: tok_count as usize,
        mir_pool_ref_tokens,
        declared_axioms,
        crlf_mode,
        has_bom,
    })
}
