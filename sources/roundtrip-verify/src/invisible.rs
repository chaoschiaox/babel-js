//! `Rattle` / `AnTT` `tools/invisible-characters` Trojan-Source & Format-Character Gate (`RV-RT-1`).
//!
//! Independently scans raw source bytes (classifying live code vs. comments/string literals) and rejects:
//! 1. **Live code**: Any non-ASCII codepoint (`ch > '\x7f'`), Trojan-Source bidi controls
//!    (`CVE-2021-42574`), homoglyph identifiers, `U+00A0` NBSPs, zero-width format characters,
//!    and Unicode Private-Use codepoints.
//! 2. **Comments & string literals**: All Trojan-Source bidi overrides/isolates (`U+061C`,
//!    `U+200E`, `U+200F`, `U+202A..=U+202E`, `U+2066..=U+2069`), zero-width spaces/joiners &
//!    invisible math operators (`U+00AD`, `U+034F`, `U+180E`, `U+200B..=U+200D`, `U+2060..=U+2064`),
//!    mid-file `U+FEFF` BOMs, inkless blanks (`U+115F`, `U+1160`, `U+2800`, `U+3164`, `U+FFA0`),
//!    and Private-Use codepoints (`U+E000..=U+F8FF`, `U+F0000..=U+FFFFD`, `U+100000..=U+10FFFD`).

/// Role of each byte in a JS, C++20, or C# 13 source buffer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteRole {
    /// Active code outside comments and string/character literals.
    LiveCode,
    /// Inside `// ...` or `/* ... */` comment.
    Comment,
    /// Inside `"..."` or `'...'` literal.
    Literal,
}

/// Source language lexical family for accurate quote/literal boundary classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceLang {
    /// Typed JavaScript (`"..."`, `'...'`).
    Js,
    /// C++20 (`1'000` digit separators, `R"delim(...)delim"` raw strings, `"..."`, `'...'`).
    Cpp20,
    /// C# 13 (`@"..."` verbatim strings with `""` escape, `"""..."""` raw strings, `"..."`, `'...'`).
    CSharp13,
}

/// Classify every byte of a JS source text into `LiveCode`, `Comment`, or `Literal`.
pub fn classify_source_bytes(src: &str) -> Vec<ByteRole> {
    classify_source_bytes_for_lang(src, SourceLang::Js)
}

/// Language-aware byte classifier preventing quote-polarity desync from C++20 `pp-number` digit
/// separators (`1'000`) vs prefixed character literals (`u'a'`, `U'a'`, `L'a'`, `u8'a'`),
/// token-bounded C++20 raw string literals (`[L|u|U|u8]R"delim(...)delim"`), and C# 13
/// regular/verbatim/interpolated/raw string literals (`@"..."`, `$@"..."`, `@$"..."`, `$"..."`, `"""..."""`).
pub fn classify_source_bytes_for_lang(src: &str, lang: SourceLang) -> Vec<ByteRole> {
    if lang != SourceLang::Js {
        return classify_source_bytes_inner(src, lang, false).0;
    }
    let (roles_script, saw_esm_script, _unclosed_script) =
        classify_source_bytes_inner(src, SourceLang::Js, false);
    if !saw_esm_script && !src.contains("import") && !src.contains("export") {
        return roles_script;
    }
    let (roles_esm, saw_esm_mod, unclosed_mod) =
        classify_source_bytes_inner(src, SourceLang::Js, true);
    match (saw_esm_script, saw_esm_mod) {
        (false, false) => roles_script,
        (true, true) if !unclosed_mod => roles_esm,
        _ => roles_script
            .into_iter()
            .zip(roles_esm)
            .map(|(r_cs, r_esm)| {
                if r_cs == ByteRole::LiveCode || r_esm == ByteRole::LiveCode {
                    ByteRole::LiveCode
                } else if r_cs == ByteRole::Literal || r_esm == ByteRole::Literal {
                    ByteRole::Literal
                } else {
                    ByteRole::Comment
                }
            })
            .collect(),
    }
}

fn classify_source_bytes_inner(
    src: &str,
    lang: SourceLang,
    js_file_is_esm: bool,
) -> (Vec<ByteRole>, bool, bool) {
    #[derive(Clone, Copy)]
    struct CsInterpFrame {
        is_verbatim: bool,
        raw_quotes: usize,
        dollar_cnt: usize,
        brace_depth: usize,
        paren_depth: usize,
        in_format_spec: bool,
    }
    let is_ident_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut roles = vec![ByteRole::LiveCode; n];
    let mut saw_top_esm = false;
    let mut had_unclosed_lit = false;
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum JsBraceKind {
        StatementOrDecl,
        ArrowBody,
        ExprValue,
        TemplateHole,
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum JsScopeFlags {
        FnOrArrow(bool, bool),
        ClassBody,
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum RparenFollow {
        Arrow,
        Brace,
        Other,
    }
    #[derive(Clone, Copy)]
    struct JsConciseArrowFrame {
        arrow_pos: usize,
        base_brace_len: usize,
        base_pb_depth: usize,
        ternary_depth: usize,
        is_async: bool,
    }
    let has_js_line_term_between = |bytes_ref: &[u8], lo: usize, hi: usize| -> bool {
        let mut idx = lo;
        while idx < hi {
            if bytes_ref[idx] == b'\n' || bytes_ref[idx] == b'\r' {
                return true;
            }
            if idx + 2 < hi
                && bytes_ref[idx] == 0xE2
                && bytes_ref[idx + 1] == 0x80
                && (bytes_ref[idx + 2] == 0xA8 || bytes_ref[idx + 2] == 0xA9)
            {
                return true;
            }
            idx += 1;
        }
        false
    };
    let count_unmatched_ternary_qmarks_before = |roles: &[ByteRole], open_p: usize| -> usize {
        let mut dp = 0i32;
        let mut db = 0i32;
        let mut dk = 0i32;
        let mut seen_colon = 0i32;
        let mut unmatched_q = 0usize;
        let mut cur = open_p;
        while cur > 0 {
            cur -= 1;
            if roles[cur] != ByteRole::LiveCode {
                continue;
            }
            let b = bytes[cur];
            match b {
                b')' => dp += 1,
                b'(' => {
                    if dp == 0 {
                        break;
                    }
                    dp -= 1;
                }
                b'}' => db += 1,
                b'{' => {
                    if db == 0 {
                        break;
                    }
                    db -= 1;
                }
                b']' => dk += 1,
                b'[' => {
                    if dk == 0 {
                        break;
                    }
                    dk -= 1;
                }
                b';' if dp == 0 && db == 0 && dk == 0 => break,
                b'=' if dp == 0 && db == 0 && dk == 0 => {
                    let prev_b = if cur > 0 && roles[cur - 1] == ByteRole::LiveCode {
                        bytes[cur - 1]
                    } else {
                        0
                    };
                    let next_b = if cur + 1 < n && roles[cur + 1] == ByteRole::LiveCode {
                        bytes[cur + 1]
                    } else {
                        0
                    };
                    if !matches!(prev_b, b'=' | b'!' | b'<' | b'>') && next_b != b'=' {
                        break;
                    }
                }
                b':' if dp == 0 && db == 0 && dk == 0 => {
                    seen_colon += 1;
                }
                b'?' if dp == 0 && db == 0 && dk == 0 => {
                    let prev_b = if cur > 0 && roles[cur - 1] == ByteRole::LiveCode {
                        bytes[cur - 1]
                    } else {
                        0
                    };
                    let next_b = if cur + 1 < n && roles[cur + 1] == ByteRole::LiveCode {
                        bytes[cur + 1]
                    } else {
                        0
                    };
                    let is_opt_chain = next_b == b'.'
                        && !(cur + 2 < n
                            && roles[cur + 2] == ByteRole::LiveCode
                            && bytes[cur + 2].is_ascii_digit());
                    if prev_b != b'?' && next_b != b'?' && !is_opt_chain {
                        if seen_colon > 0 {
                            seen_colon -= 1;
                        } else {
                            unmatched_q += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        unmatched_q
    };
    let can_open_arrow_with_ret_colon = |roles: &[ByteRole], open_p: usize| -> bool {
        let mut pcur = open_p;
        let prev_lv = loop {
            if pcur == 0 {
                break None;
            }
            pcur -= 1;
            if roles[pcur] == ByteRole::Comment
                || (roles[pcur] == ByteRole::LiveCode && bytes[pcur].is_ascii_whitespace())
            {
                continue;
            }
            break Some(pcur);
        };
        let Some(pe) = prev_lv else {
            return true;
        };
        if roles[pe] != ByteRole::LiveCode {
            return false;
        }
        let pb = bytes[pe];
        if matches!(pb, b')' | b']' | b'}' | b'.') {
            return false;
        }
        if is_ident_byte(pb) {
            let mut ps = pe;
            while ps > 0 && roles[ps - 1] == ByteRole::LiveCode && is_ident_byte(bytes[ps - 1]) {
                ps -= 1;
            }
            // Check for `obj.async(...)` member call
            let mut dcur = ps;
            while dcur > 0 {
                dcur -= 1;
                if roles[dcur] == ByteRole::Comment
                    || (roles[dcur] == ByteRole::LiveCode && bytes[dcur].is_ascii_whitespace())
                {
                    continue;
                }
                if roles[dcur] == ByteRole::LiveCode && bytes[dcur] == b'.' {
                    return false;
                }
                break;
            }
            let kw = &bytes[ps..=pe];
            if kw == b"async" {
                return !has_js_line_term_between(bytes, pe, open_p);
            }
            return matches!(
                kw,
                b"return"
                    | b"throw"
                    | b"case"
                    | b"yield"
                    | b"await"
                    | b"typeof"
                    | b"void"
                    | b"delete"
                    | b"new"
                    | b"in"
                    | b"instanceof"
                    | b"of"
                    | b"else"
                    | b"do"
            );
        }
        true
    };
    // Forward scanner from `(` at `open_p`: finds matching `)` (skipping comments, strings, templates, & RegExps)
    // and classifies whether `)` (or `): RetType`) is followed by `=>`, `{`, or neither!
    let classify_rparen_follow = |roles: &[ByteRole],
                                  open_p: usize,
                                  unmatched_ternary_qmarks: usize,
                                  in_obj_or_class_container: (bool, bool),
                                  encl_await_yield: (bool, bool)|
     -> (RparenFollow, bool) {
        let (in_obj_lit, in_class_body) = in_obj_or_class_container;
        // Determine whether `open_p` sits after a synchronous `function`/`method` header where `await`/`yield`
        // are ordinary identifiers (`[~Await, ~Yield]`) rather than unary keywords!
        let (allow_await_kw, allow_yield_kw) = {
            let prev_tok_before = |pos: usize| -> Option<(usize, usize)> {
                let mut c = pos;
                let end_i = loop {
                    if c == 0 {
                        break None;
                    }
                    c -= 1;
                    if roles[c] == ByteRole::Comment
                        || (roles[c] == ByteRole::LiveCode && bytes[c].is_ascii_whitespace())
                    {
                        continue;
                    }
                    break Some(c);
                }?;
                if roles[end_i] != ByteRole::LiveCode {
                    return Some((end_i, end_i));
                }
                if is_ident_byte(bytes[end_i]) {
                    let mut s_i = end_i;
                    while s_i > 0
                        && roles[s_i - 1] == ByteRole::LiveCode
                        && is_ident_byte(bytes[s_i - 1])
                    {
                        s_i -= 1;
                    }
                    Some((s_i, end_i))
                } else {
                    Some((end_i, end_i))
                }
            };
            // Skip optional `<TypeParams>` right before `(`
            let mut anchor = open_p;
            if let Some((_, e0)) = prev_tok_before(anchor) {
                if roles[e0] == ByteRole::LiveCode && bytes[e0] == b'>' {
                    let mut ad = 1i32;
                    let mut aq = e0;
                    while aq > 0 && ad > 0 {
                        aq -= 1;
                        if roles[aq] == ByteRole::LiveCode {
                            if bytes[aq] == b'>' {
                                ad += 1;
                            } else if bytes[aq] == b'<' {
                                ad -= 1;
                            }
                        }
                    }
                    if ad == 0 {
                        anchor = aq;
                    }
                }
            }
            if let Some((s1, e1)) = prev_tok_before(anchor) {
                let t1 = &bytes[s1..=e1];
                if t1 == b"*" {
                    // `function*(...)` or `[async] *m(...)` (`[no LineTerminator here]` after `async`!)
                    if let Some((s2, e2)) = prev_tok_before(s1) {
                        let t2 = &bytes[s2..=e2];
                        if t2 == b"async" && !has_js_line_term_between(bytes, e2, s1) {
                            (true, true)
                        } else if t2 == b"function" {
                            let is_as = prev_tok_before(s2).is_some_and(|(s3, e3)| {
                                &bytes[s3..=e3] == b"async"
                                    && !has_js_line_term_between(bytes, e3, s2)
                            });
                            (is_as, true)
                        } else if in_obj_lit || in_class_body {
                            (false, true)
                        } else {
                            encl_await_yield
                        }
                    } else {
                        encl_await_yield
                    }
                } else if t1 == b"function" {
                    let is_as = prev_tok_before(s1).is_some_and(|(s2, e2)| {
                        &bytes[s2..=e2] == b"async" && !has_js_line_term_between(bytes, e2, s1)
                    });
                    (is_as, false)
                } else {
                    // Check named `function [*] name(`, identifier method `name(`, string-literal method `"m"(`,
                    // numeric-literal method `0(` / `.5(`, or computed-property method `[k](` (`[R21-A-CRIT-05]`)!
                    let prop_head_opt: Option<(usize, bool)> = if (in_obj_lit || in_class_body)
                        && roles[e1] == ByteRole::LiveCode
                        && (bytes[e1] == b'.' || bytes[s1].is_ascii_digit())
                    {
                        let mut np = e1;
                        while np > 0 && roles[np - 1] == ByteRole::LiveCode {
                            let pb = bytes[np - 1];
                            if pb.is_ascii_alphanumeric() || pb == b'_' || pb == b'.' {
                                np -= 1;
                            } else if (pb == b'+' || pb == b'-')
                                && np >= 2
                                && roles[np - 2] == ByteRole::LiveCode
                                && matches!(bytes[np - 2], b'e' | b'E')
                            {
                                np -= 2;
                            } else {
                                break;
                            }
                        }
                        Some((np, false))
                    } else if roles[e1] == ByteRole::LiveCode
                        && is_ident_byte(bytes[e1])
                        && !bytes[s1].is_ascii_digit()
                        && !matches!(
                            t1,
                            b"return"
                                | b"throw"
                                | b"case"
                                | b"delete"
                                | b"void"
                                | b"typeof"
                                | b"in"
                                | b"instanceof"
                                | b"new"
                                | b"do"
                                | b"else"
                                | b"await"
                                | b"yield"
                                | b"of"
                        )
                    {
                        let mut m_start = s1;
                        if m_start > 0
                            && roles[m_start - 1] == ByteRole::LiveCode
                            && bytes[m_start - 1] == b'#'
                        {
                            m_start -= 1;
                        }
                        Some((m_start, true))
                    } else if (in_obj_lit || in_class_body) && roles[e1] == ByteRole::Literal {
                        let mut lp = e1;
                        while lp > 0 && roles[lp - 1] == ByteRole::Literal {
                            lp -= 1;
                        }
                        Some((lp, false))
                    } else if (in_obj_lit || in_class_body)
                        && roles[e1] == ByteRole::LiveCode
                        && bytes[e1] == b']'
                    {
                        let mut kd = 1usize;
                        let mut kp = e1;
                        while kp > 0 && kd > 0 {
                            kp -= 1;
                            if roles[kp] == ByteRole::LiveCode {
                                if bytes[kp] == b']' {
                                    kd += 1;
                                } else if bytes[kp] == b'[' {
                                    kd -= 1;
                                }
                            }
                        }
                        if kd == 0 {
                            Some((kp, false))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((m_start, can_be_named_fn)) = prop_head_opt {
                        let mut cur_prev = prev_tok_before(m_start);
                        let mut fn_is_decl: Option<(bool, bool)> = None;
                        if can_be_named_fn {
                            if let Some((s2, e2)) = cur_prev {
                                let t2 = &bytes[s2..=e2];
                                if t2 == b"function" {
                                    let is_as = prev_tok_before(s2).is_some_and(|(s3, e3)| {
                                        &bytes[s3..=e3] == b"async"
                                            && !has_js_line_term_between(bytes, e3, s2)
                                    });
                                    fn_is_decl = Some((is_as, false));
                                } else if t2 == b"*" {
                                    if let Some((s3, e3)) = prev_tok_before(s2) {
                                        if &bytes[s3..=e3] == b"function" {
                                            let is_as =
                                                prev_tok_before(s3).is_some_and(|(s4, e4)| {
                                                    &bytes[s4..=e4] == b"async"
                                                        && !has_js_line_term_between(bytes, e4, s3)
                                                });
                                            fn_is_decl = Some((is_as, true));
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(pair) = fn_is_decl {
                            pair
                        } else if in_obj_lit || in_class_body {
                            let mut m_async = false;
                            let mut m_gen = false;
                            let mut head_s = m_start;
                            for _ in 0..4 {
                                let Some((ms, me)) = cur_prev else {
                                    break;
                                };
                                if roles[me] == ByteRole::LiveCode && bytes[me] == b'*' {
                                    m_gen = true;
                                    head_s = ms;
                                    cur_prev = prev_tok_before(ms);
                                    continue;
                                }
                                if roles[me] == ByteRole::LiveCode && is_ident_byte(bytes[me]) {
                                    let mw = &bytes[ms..=me];
                                    if mw == b"async" {
                                        if has_js_line_term_between(bytes, me, head_s) {
                                            break;
                                        }
                                        m_async = true;
                                        head_s = ms;
                                        cur_prev = prev_tok_before(ms);
                                        continue;
                                    }
                                    if matches!(
                                        mw,
                                        b"get"
                                            | b"set"
                                            | b"static"
                                            | b"public"
                                            | b"private"
                                            | b"protected"
                                            | b"readonly"
                                            | b"override"
                                    ) {
                                        head_s = ms;
                                        cur_prev = prev_tok_before(ms);
                                        continue;
                                    }
                                }
                                break;
                            }
                            let valid_method_boundary = match cur_prev {
                                Some((_, pe)) if roles[pe] == ByteRole::LiveCode => {
                                    if in_obj_lit {
                                        bytes[pe] == b'{' || bytes[pe] == b','
                                    } else {
                                        bytes[pe] == b'{'
                                            || bytes[pe] == b';'
                                            || bytes[pe] == b'}'
                                            || has_js_line_term_between(bytes, pe, head_s)
                                    }
                                }
                                Some((_, pe)) if in_class_body => {
                                    has_js_line_term_between(bytes, pe, head_s)
                                }
                                _ => false,
                            };
                            if valid_method_boundary {
                                (m_async, m_gen)
                            } else {
                                encl_await_yield
                            }
                        } else {
                            encl_await_yield
                        }
                    } else {
                        encl_await_yield
                    }
                }
            } else {
                encl_await_yield
            }
        };
        let is_regex_kw = |kw: &[u8]| -> bool {
            if kw == b"await" {
                return allow_await_kw;
            }
            if kw == b"yield" {
                return allow_yield_kw;
            }
            matches!(
                kw,
                b"return"
                    | b"throw"
                    | b"case"
                    | b"delete"
                    | b"void"
                    | b"typeof"
                    | b"in"
                    | b"instanceof"
                    | b"new"
                    | b"do"
                    | b"else"
                    | b"of"
            )
        };
        // Returns `Some((next_pos, is_comment_only))` when `pos` starts a comment, string, template, or RegExp literal!
        let step_non_code = |pos: usize, slash_is_regex: bool| -> Option<(usize, bool)> {
            if pos + 1 < n && bytes[pos] == b'/' && bytes[pos + 1] == b'/' {
                let mut q = pos + 2;
                while q < n && bytes[q] != b'\n' && bytes[q] != b'\r' {
                    q += 1;
                }
                return Some((q, true));
            }
            if pos + 1 < n && bytes[pos] == b'/' && bytes[pos + 1] == b'*' {
                let mut q = pos + 2;
                while q + 1 < n && !(bytes[q] == b'*' && bytes[q + 1] == b'/') {
                    q += 1;
                }
                return Some(((q + 2).min(n), true));
            }
            if bytes[pos] == b'\'' || bytes[pos] == b'"' {
                let qt = bytes[pos];
                let mut q = pos + 1;
                while q < n && bytes[q] != b'\n' && bytes[q] != b'\r' {
                    if bytes[q] == b'\\' {
                        if q + 2 < n && bytes[q + 1] == b'\r' && bytes[q + 2] == b'\n' {
                            q += 3;
                        } else {
                            q = (q + 2).min(n);
                        }
                        continue;
                    }
                    if bytes[q] == qt {
                        return Some((q + 1, false));
                    }
                    q += 1;
                }
                return Some((q, false));
            }
            if bytes[pos] == b'`' {
                let mut q = pos + 1;
                let mut in_raw = true;
                let mut hole_stack: Vec<usize> = Vec::new();
                let mut h_slash_rx = true;
                let mut h_crossed_nl = false;
                while q < n {
                    if in_raw {
                        if bytes[q] == b'\\' {
                            q = (q + 2).min(n);
                            continue;
                        }
                        if q + 1 < n && bytes[q] == b'$' && bytes[q + 1] == b'{' {
                            hole_stack.push(0);
                            in_raw = false;
                            h_slash_rx = true;
                            h_crossed_nl = false;
                            q += 2;
                            continue;
                        }
                        if bytes[q] == b'`' {
                            if hole_stack.is_empty() {
                                return Some((q + 1, false));
                            }
                            in_raw = false;
                            h_slash_rx = false;
                            h_crossed_nl = false;
                            q += 1;
                            continue;
                        }
                        q += 1;
                    } else {
                        if bytes[q].is_ascii_whitespace() {
                            if bytes[q] == b'\n' || bytes[q] == b'\r' {
                                h_crossed_nl = true;
                            }
                            q += 1;
                            continue;
                        }
                        if q + 2 < n
                            && bytes[q] == 0xE2
                            && bytes[q + 1] == 0x80
                            && (bytes[q + 2] == 0xA8 || bytes[q + 2] == 0xA9)
                        {
                            h_crossed_nl = true;
                            q += 3;
                            continue;
                        }
                        if q + 1 < n && bytes[q] == b'/' && bytes[q + 1] == b'/' {
                            q += 2;
                            while q < n && bytes[q] != b'\n' && bytes[q] != b'\r' {
                                if q + 2 < n
                                    && bytes[q] == 0xE2
                                    && bytes[q + 1] == 0x80
                                    && (bytes[q + 2] == 0xA8 || bytes[q + 2] == 0xA9)
                                {
                                    break;
                                }
                                q += 1;
                            }
                            continue;
                        }
                        if q + 1 < n && bytes[q] == b'/' && bytes[q + 1] == b'*' {
                            let c0 = q;
                            q += 2;
                            while q + 1 < n && !(bytes[q] == b'*' && bytes[q + 1] == b'/') {
                                q += 1;
                            }
                            q = (q + 2).min(n);
                            if has_js_line_term_between(bytes, c0, q) {
                                h_crossed_nl = true;
                            }
                            continue;
                        }
                        if bytes[q] == b'\'' || bytes[q] == b'"' {
                            let qt = bytes[q];
                            q += 1;
                            while q < n && bytes[q] != b'\n' && bytes[q] != b'\r' {
                                if bytes[q] == b'\\' {
                                    q = (q + 2).min(n);
                                    continue;
                                }
                                if bytes[q] == qt {
                                    q += 1;
                                    break;
                                }
                                q += 1;
                            }
                            h_slash_rx = false;
                            h_crossed_nl = false;
                            continue;
                        }
                        if bytes[q] == b'`' {
                            in_raw = true;
                            h_crossed_nl = false;
                            q += 1;
                            continue;
                        }
                        if bytes[q] == b'/' && h_slash_rx {
                            q += 1;
                            let mut in_cls = false;
                            while q < n && bytes[q] != b'\n' && bytes[q] != b'\r' {
                                if bytes[q] == b'\\' {
                                    q = (q + 2).min(n);
                                    continue;
                                }
                                if bytes[q] == b'[' {
                                    in_cls = true;
                                } else if bytes[q] == b']' {
                                    in_cls = false;
                                } else if bytes[q] == b'/' && !in_cls {
                                    q += 1;
                                    while q < n && bytes[q].is_ascii_alphabetic() {
                                        q += 1;
                                    }
                                    break;
                                }
                                q += 1;
                            }
                            h_slash_rx = false;
                            h_crossed_nl = false;
                            continue;
                        }
                        if is_ident_byte(bytes[q]) {
                            let s0 = q;
                            q += 1;
                            while q < n && is_ident_byte(bytes[q]) {
                                q += 1;
                            }
                            let prev_dot = s0 > 0 && bytes[s0 - 1] == b'.';
                            h_slash_rx = !prev_dot && is_regex_kw(&bytes[s0..q]);
                            h_crossed_nl = false;
                            continue;
                        }
                        if (bytes[q] == b'+' || bytes[q] == b'-')
                            && q + 1 < n
                            && bytes[q + 1] == bytes[q]
                        {
                            // Postfix `x++` (same line, `!h_slash_rx`) keeps `h_slash_rx = false`; prefix `++x` sets `true`!
                            if h_slash_rx || h_crossed_nl {
                                h_slash_rx = true;
                            }
                            h_crossed_nl = false;
                            q += 2;
                            continue;
                        }
                        if bytes[q] == b'{' {
                            if let Some(top) = hole_stack.last_mut() {
                                *top += 1;
                            }
                            h_slash_rx = true;
                            h_crossed_nl = false;
                            q += 1;
                        } else if bytes[q] == b'}' {
                            if hole_stack.last().copied().unwrap_or(0) == 0 {
                                hole_stack.pop();
                                in_raw = true;
                            } else if let Some(top) = hole_stack.last_mut() {
                                *top -= 1;
                                h_slash_rx = false;
                            }
                            h_crossed_nl = false;
                            q += 1;
                        } else {
                            h_slash_rx = !matches!(bytes[q], b')' | b']');
                            h_crossed_nl = false;
                            q += 1;
                        }
                    }
                }
                return Some((q, false));
            }
            if bytes[pos] == b'/' && slash_is_regex {
                let mut q = pos + 1;
                let mut in_cls = false;
                while q < n && bytes[q] != b'\n' && bytes[q] != b'\r' {
                    if bytes[q] == b'\\' {
                        q = (q + 2).min(n);
                        continue;
                    }
                    if bytes[q] == b'[' {
                        in_cls = true;
                    } else if bytes[q] == b']' {
                        in_cls = false;
                    } else if bytes[q] == b'/' && !in_cls {
                        q += 1;
                        while q < n && bytes[q].is_ascii_alphabetic() {
                            q += 1;
                        }
                        return Some((q, false));
                    }
                    q += 1;
                }
            }
            None
        };
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum MiniBrace {
            ExprObj(bool, i32, i32),
            FnOrClassBody(bool, i32, i32, bool, bool, bool),
            StmtBlock(i32, i32),
        }
        let step_num_lit = |pos: usize| -> Option<usize> {
            if !bytes[pos].is_ascii_digit() {
                return None;
            }
            let mut q = pos;
            if bytes[q] == b'0'
                && q + 1 < n
                && matches!(bytes[q + 1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O')
            {
                q += 2;
                while q < n && (bytes[q].is_ascii_hexdigit() || bytes[q] == b'_') {
                    q += 1;
                }
                if q < n && bytes[q] == b'n' {
                    q += 1;
                }
                return Some(q);
            }
            while q < n && (bytes[q].is_ascii_digit() || bytes[q] == b'_') {
                q += 1;
            }
            if q < n && bytes[q] == b'.' {
                q += 1;
                while q < n && (bytes[q].is_ascii_digit() || bytes[q] == b'_') {
                    q += 1;
                }
            }
            if q < n && matches!(bytes[q], b'e' | b'E') {
                q += 1;
                if q < n && matches!(bytes[q], b'+' | b'-') {
                    q += 1;
                }
                while q < n && (bytes[q].is_ascii_digit() || bytes[q] == b'_') {
                    q += 1;
                }
            }
            if q < n && bytes[q] == b'n' {
                q += 1;
            }
            Some(q)
        };
        let mut p = open_p;
        let mut dp = 0i32;
        let mut dk = 0i32;
        let mut brace_base_dp = 1i32;
        let mut brace_base_dk = 0i32;
        let mut slash_rx = true;
        let mut in_stmt_ctx = false;
        let mut at_stmt_start = false;
        let mut open_ternary_in_stmt = 0i32;
        let mut saw_case_or_default_in_stmt = false;
        let mut cur_await = allow_await_kw;
        let mut cur_yield = allow_yield_kw;
        let mut mini_braces: Vec<MiniBrace> = Vec::new();
        let mut concise_arrows: Vec<(i32, usize, bool)> = Vec::new();
        let mut pending_async = false;
        let mut pending_gen = false;
        let mut pending_ctrl_kw = false;
        let mut paren_flags_stack: Vec<(bool, bool, bool)> = Vec::new();
        let mut last_close_paren_flags = (false, false, false);
        let mut prev_was_arrow = false;
        let mut prev_was_rparen = false;
        let mut prev_was_stmt_block_kw = false;
        let mut prev_was_fn_or_cls_kw = false;
        let mut fn_or_cls_was_decl = false;
        let mut pending_class_hdr: Option<(i32, i32, usize, bool)> = None;
        let mut crossed_nl_since_tok = false;
        let mut saw_param_colon = false;
        let mut dp1_ternary_qmarks = 0usize;
        while p < n {
            if bytes[p].is_ascii_whitespace() {
                if bytes[p] == b'\n' || bytes[p] == b'\r' {
                    pending_async = false;
                    crossed_nl_since_tok = true;
                }
                p += 1;
                continue;
            }
            if p + 2 < n
                && bytes[p] == 0xE2
                && bytes[p + 1] == 0x80
                && (bytes[p + 2] == 0xA8 || bytes[p + 2] == 0xA9)
            {
                pending_async = false;
                crossed_nl_since_tok = true;
                p += 3;
                continue;
            }
            if let Some((np, is_cmt)) = step_non_code(p, slash_rx) {
                if is_cmt {
                    if has_js_line_term_between(bytes, p, np.saturating_sub(1)) {
                        pending_async = false;
                        crossed_nl_since_tok = true;
                    }
                } else {
                    slash_rx = false;
                    at_stmt_start = false;
                    pending_async = false;
                    pending_gen = false;
                    pending_ctrl_kw = false;
                    prev_was_arrow = false;
                    prev_was_rparen = false;
                    prev_was_stmt_block_kw = false;
                    prev_was_fn_or_cls_kw = false;
                    crossed_nl_since_tok = false;
                }
                p = np;
                continue;
            }
            if let Some(np) = step_num_lit(p) {
                slash_rx = false;
                at_stmt_start = false;
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                crossed_nl_since_tok = false;
                p = np;
                continue;
            }
            let b = bytes[p];
            if is_ident_byte(b) {
                let s0 = p;
                p += 1;
                while p < n && is_ident_byte(bytes[p]) {
                    p += 1;
                }
                let prev_dot = s0 > 0 && bytes[s0 - 1] == b'.';
                let w = &bytes[s0..p];
                let (eff_await, eff_yield) = concise_arrows
                    .last()
                    .map(|(_, _, a)| (*a, false))
                    .unwrap_or((cur_await, cur_yield));
                slash_rx = !prev_dot
                    && (if w == b"await" {
                        eff_await
                    } else if w == b"yield" {
                        eff_yield
                    } else {
                        is_regex_kw(w)
                    });
                let was_at_stmt_start = in_stmt_ctx && at_stmt_start;
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw =
                    !prev_dot && matches!(w, b"else" | b"do" | b"try" | b"finally");
                prev_was_fn_or_cls_kw = !prev_dot && matches!(w, b"class" | b"function");
                if prev_was_fn_or_cls_kw {
                    fn_or_cls_was_decl = was_at_stmt_start;
                }
                if !prev_dot && w == b"class" {
                    pending_class_hdr = Some((dp, dk, mini_braces.len(), was_at_stmt_start));
                }
                pending_ctrl_kw = !prev_dot
                    && ((w == b"await" && pending_ctrl_kw)
                        || matches!(
                            w,
                            b"if" | b"while" | b"for" | b"switch" | b"with" | b"catch"
                        ));
                if in_stmt_ctx && !prev_dot && matches!(w, b"case" | b"default") {
                    saw_case_or_default_in_stmt = true;
                }
                at_stmt_start = in_stmt_ctx && prev_was_stmt_block_kw;
                crossed_nl_since_tok = false;
                if !prev_dot && w == b"async" {
                    pending_async = true;
                } else if !matches!(w, b"function") {
                    // Keep `pending_async` across single identifier `async x =>` ONLY if no LineTerminator and `=>` immediately follows!
                    let mut look = p;
                    let mut crossed_nl = false;
                    while look < n && bytes[look].is_ascii_whitespace() {
                        if bytes[look] == b'\n' || bytes[look] == b'\r' {
                            crossed_nl = true;
                        }
                        look += 1;
                    }
                    if crossed_nl
                        || !(look + 1 < n && bytes[look] == b'=' && bytes[look + 1] == b'>')
                    {
                        pending_async = false;
                    }
                }
                pending_gen = false;
                continue;
            }
            if (b == b'+' || b == b'-') && p + 1 < n && bytes[p + 1] == b {
                // Postfix `i++` (same line, `!slash_rx`) keeps `slash_rx = false`; prefix `++x` sets `slash_rx = true`!
                if slash_rx || crossed_nl_since_tok {
                    slash_rx = true;
                }
                crossed_nl_since_tok = false;
                at_stmt_start = false;
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                p += 2;
                continue;
            }
            if b == b'=' && p + 1 < n && bytes[p + 1] == b'>' {
                let is_as = pending_async || last_close_paren_flags.0;
                at_stmt_start = false;
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = true;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                slash_rx = true;
                // Check if concise body (not followed by `{`)
                let mut look = p + 2;
                while look < n && bytes[look].is_ascii_whitespace() {
                    look += 1;
                }
                if look < n && bytes[look] == b'{' {
                    last_close_paren_flags = (is_as, false, false);
                } else {
                    concise_arrows.push((dp, mini_braces.len(), is_as));
                }
                p += 2;
                continue;
            }
            if b == b'(' {
                crossed_nl_since_tok = false;
                paren_flags_stack.push((pending_async, pending_gen, pending_ctrl_kw));
                at_stmt_start = false;
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                dp += 1;
                slash_rx = true;
            } else if b == b')' {
                crossed_nl_since_tok = false;
                while concise_arrows
                    .last()
                    .is_some_and(|(adp, abl, _)| *adp >= dp && *abl == mini_braces.len())
                {
                    concise_arrows.pop();
                }
                last_close_paren_flags = paren_flags_stack.pop().unwrap_or((false, false, false));
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                prev_was_arrow = false;
                prev_was_rparen = true;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                dp -= 1;
                if pending_class_hdr.is_some_and(|(cdp, _, _, _)| dp < cdp) {
                    pending_class_hdr = None;
                }
                slash_rx = last_close_paren_flags.2
                    && in_stmt_ctx
                    && dp == brace_base_dp
                    && dk == brace_base_dk;
                at_stmt_start = slash_rx;
                if dp == 0 {
                    p += 1;
                    break;
                }
            } else if b == b'[' {
                crossed_nl_since_tok = false;
                at_stmt_start = false;
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                dk += 1;
                slash_rx = true;
            } else if b == b']' {
                crossed_nl_since_tok = false;
                at_stmt_start = false;
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                dk = (dk - 1).max(0);
                if pending_class_hdr.is_some_and(|(cdp, cdk, _, _)| dp == cdp && dk < cdk) {
                    pending_class_hdr = None;
                }
                slash_rx = false;
            } else if b == b'{' {
                crossed_nl_since_tok = false;
                let class_hdr_match = pending_class_hdr.filter(|(cdp, cdk, cmb, _)| {
                    *cdp == dp && *cdk == dk && *cmb == mini_braces.len()
                });
                if class_hdr_match.is_some() {
                    pending_class_hdr = None;
                }
                let kind = if prev_was_arrow {
                    let prev_aw = cur_await;
                    let prev_yl = cur_yield;
                    cur_await = last_close_paren_flags.0;
                    cur_yield = false;
                    MiniBrace::FnOrClassBody(
                        in_stmt_ctx,
                        brace_base_dp,
                        brace_base_dk,
                        prev_aw,
                        prev_yl,
                        false,
                    )
                } else if prev_was_stmt_block_kw {
                    MiniBrace::StmtBlock(brace_base_dp, brace_base_dk)
                } else if let Some((_, _, _, cls_was_decl)) = class_hdr_match {
                    let prev_aw = cur_await;
                    let prev_yl = cur_yield;
                    cur_await = false;
                    cur_yield = false;
                    MiniBrace::FnOrClassBody(
                        in_stmt_ctx,
                        brace_base_dp,
                        brace_base_dk,
                        prev_aw,
                        prev_yl,
                        cls_was_decl,
                    )
                } else if prev_was_fn_or_cls_kw {
                    let prev_aw = cur_await;
                    let prev_yl = cur_yield;
                    cur_await = pending_async;
                    cur_yield = pending_gen;
                    MiniBrace::FnOrClassBody(
                        in_stmt_ctx,
                        brace_base_dp,
                        brace_base_dk,
                        prev_aw,
                        prev_yl,
                        fn_or_cls_was_decl,
                    )
                } else if (in_stmt_ctx && at_stmt_start) || last_close_paren_flags.2 {
                    MiniBrace::StmtBlock(brace_base_dp, brace_base_dk)
                } else if prev_was_rparen {
                    let prev_aw = cur_await;
                    let prev_yl = cur_yield;
                    cur_await = last_close_paren_flags.0;
                    cur_yield = last_close_paren_flags.1;
                    MiniBrace::FnOrClassBody(
                        in_stmt_ctx,
                        brace_base_dp,
                        brace_base_dk,
                        prev_aw,
                        prev_yl,
                        fn_or_cls_was_decl || in_stmt_ctx,
                    )
                } else {
                    MiniBrace::ExprObj(in_stmt_ctx, brace_base_dp, brace_base_dk)
                };
                in_stmt_ctx = !matches!(kind, MiniBrace::ExprObj(..));
                at_stmt_start = in_stmt_ctx;
                brace_base_dp = dp;
                brace_base_dk = dk;
                open_ternary_in_stmt = 0;
                saw_case_or_default_in_stmt = false;
                mini_braces.push(kind);
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                slash_rx = true;
            } else if b == b'}' {
                crossed_nl_since_tok = false;
                while concise_arrows
                    .last()
                    .is_some_and(|(_, abl, _)| *abl >= mini_braces.len())
                {
                    concise_arrows.pop();
                }
                open_ternary_in_stmt = 0;
                saw_case_or_default_in_stmt = false;
                match mini_braces.pop() {
                    Some(MiniBrace::StmtBlock(bdp, bdk)) => {
                        in_stmt_ctx = true;
                        at_stmt_start = true;
                        brace_base_dp = bdp;
                        brace_base_dk = bdk;
                        slash_rx = true;
                    }
                    Some(MiniBrace::FnOrClassBody(
                        outer_stmt,
                        bdp,
                        bdk,
                        outer_aw,
                        outer_yl,
                        was_decl,
                    )) => {
                        in_stmt_ctx = outer_stmt;
                        at_stmt_start = was_decl;
                        brace_base_dp = bdp;
                        brace_base_dk = bdk;
                        cur_await = outer_aw;
                        cur_yield = outer_yl;
                        slash_rx = was_decl;
                    }
                    Some(MiniBrace::ExprObj(outer_stmt, bdp, bdk)) => {
                        in_stmt_ctx = outer_stmt;
                        at_stmt_start = false;
                        brace_base_dp = bdp;
                        brace_base_dk = bdk;
                        slash_rx = false;
                    }
                    None => {
                        at_stmt_start = false;
                        slash_rx = false;
                    }
                }
                pending_async = false;
                pending_gen = false;
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
            } else {
                crossed_nl_since_tok = false;
                if matches!(b, b';' | b',' | b'=' | b'?' | b':')
                    && pending_class_hdr.is_some_and(|(cdp, cdk, cmb, _)| {
                        dp == cdp && dk == cdk && mini_braces.len() == cmb
                    })
                {
                    pending_class_hdr = None;
                }
                if (b == b',' || b == b';') && dk == brace_base_dk {
                    while concise_arrows
                        .last()
                        .is_some_and(|(adp, abl, _)| *adp == dp && *abl == mini_braces.len())
                    {
                        concise_arrows.pop();
                    }
                }
                if dp == 1 && mini_braces.is_empty() && dk == 0 {
                    if b == b',' {
                        dp1_ternary_qmarks = 0;
                    } else if b == b'?' {
                        let pb = if p > 0 { bytes[p - 1] } else { 0 };
                        let mut look = p + 1;
                        while look < n {
                            if bytes[look].is_ascii_whitespace() {
                                look += 1;
                                continue;
                            }
                            if let Some((nx_p, true)) = step_non_code(look, false) {
                                look = nx_p;
                                continue;
                            }
                            break;
                        }
                        let nx = if look < n { bytes[look] } else { 0 };
                        let is_opt_chain = p + 1 < n
                            && bytes[p + 1] == b'.'
                            && !(p + 2 < n && bytes[p + 2].is_ascii_digit());
                        if pb != b'?'
                            && !is_opt_chain
                            && !matches!(nx, b'?' | b':' | b',' | b')' | b'=')
                        {
                            dp1_ternary_qmarks += 1;
                        }
                    } else if b == b':' {
                        if dp1_ternary_qmarks > 0 {
                            dp1_ternary_qmarks -= 1;
                        } else {
                            saw_param_colon = true;
                        }
                    }
                }
                let in_top_of_stmt = in_stmt_ctx && dp == brace_base_dp && dk == brace_base_dk;
                if b == b';' && in_top_of_stmt {
                    at_stmt_start = true;
                    open_ternary_in_stmt = 0;
                    saw_case_or_default_in_stmt = false;
                } else if b == b'?' && in_top_of_stmt {
                    let nb = if p + 1 < n { bytes[p + 1] } else { 0 };
                    let pb = if p > 0 { bytes[p - 1] } else { 0 };
                    let is_opt_chain = nb == b'.' && !(p + 2 < n && bytes[p + 2].is_ascii_digit());
                    if !is_opt_chain && nb != b'?' && pb != b'?' {
                        open_ternary_in_stmt += 1;
                    }
                    at_stmt_start = false;
                } else if b == b':' && in_top_of_stmt {
                    if saw_case_or_default_in_stmt {
                        saw_case_or_default_in_stmt = false;
                        at_stmt_start = true;
                    } else if open_ternary_in_stmt > 0 {
                        open_ternary_in_stmt -= 1;
                        at_stmt_start = false;
                    } else {
                        at_stmt_start = true;
                    }
                } else {
                    at_stmt_start = false;
                }
                if b == b'*' && prev_was_fn_or_cls_kw {
                    pending_gen = true;
                } else {
                    pending_async = false;
                    pending_gen = false;
                }
                pending_ctrl_kw = false;
                last_close_paren_flags = (false, false, false);
                prev_was_arrow = false;
                prev_was_rparen = false;
                prev_was_stmt_block_kw = false;
                prev_was_fn_or_cls_kw = false;
                slash_rx = true;
            }
            p += 1;
        }
        if dp != 0 {
            return (RparenFollow::Other, false);
        }
        while p < n {
            if bytes[p].is_ascii_whitespace() {
                p += 1;
            } else if let Some((np, is_cmt)) = step_non_code(p, false) {
                if !is_cmt {
                    break;
                }
                p = np;
            } else {
                break;
            }
        }
        if p + 1 < n && bytes[p] == b'=' && bytes[p + 1] == b'>' {
            return (RparenFollow::Arrow, false);
        }
        if p < n && bytes[p] == b'{' {
            return (RparenFollow::Brace, false);
        }
        if p < n && bytes[p] == b':' {
            // Potential `: RetType =>` or `: RetType {`!
            let mut q = p + 1;
            let mut tdp = 0i32;
            let mut tdb = 0i32;
            let mut tdk = 0i32;
            let mut tda = 0i32;
            let mut pnw: u8 = b':';
            let mut q_slash_rx = true;
            let mut just_closed_top_type_paren = false;
            while q < n {
                if bytes[q].is_ascii_whitespace() {
                    q += 1;
                    continue;
                }
                if let Some((nq, is_cmt)) = step_non_code(q, q_slash_rx) {
                    if !is_cmt {
                        pnw = b'"';
                        q_slash_rx = false;
                        just_closed_top_type_paren = false;
                    }
                    q = nq;
                    continue;
                }
                let qb = bytes[q];
                if tdp == 0 && tdb == 0 && tdk == 0 && tda == 0 {
                    if q + 1 < n && qb == b'=' && bytes[q + 1] == b'>' {
                        if just_closed_top_type_paren {
                            // `: (...) => RetType`: `=>` belongs to the function type, NOT the arrow body!
                            just_closed_top_type_paren = false;
                            pnw = b'>';
                            q_slash_rx = true;
                            q += 2;
                            continue;
                        }
                        if !can_open_arrow_with_ret_colon(roles, open_p) {
                            return (RparenFollow::Other, false);
                        }
                        if saw_param_colon || unmatched_ternary_qmarks == 0 {
                            return (RparenFollow::Arrow, true);
                        }
                        // Inside `unmatched_ternary_qmarks` open `?`s: verify matching outer `:`s exist after the arrow body!
                        let mut r = q + 2;
                        let mut rdp = 0i32;
                        let mut rdb = 0i32;
                        let mut rdk = 0i32;
                        let mut inner_q = 0i32;
                        let mut outer_colons_found = 0usize;
                        let mut rnw: u8 = b'>';
                        let mut r_slash_rx = true;
                        while r < n {
                            if bytes[r].is_ascii_whitespace() {
                                r += 1;
                                continue;
                            }
                            if let Some((nr, is_cmt)) = step_non_code(r, r_slash_rx) {
                                if !is_cmt {
                                    rnw = b'"';
                                    r_slash_rx = false;
                                }
                                r = nr;
                                continue;
                            }
                            let rb = bytes[r];
                            if is_ident_byte(rb) {
                                let s0 = r;
                                r += 1;
                                while r < n && is_ident_byte(bytes[r]) {
                                    r += 1;
                                }
                                let prev_dot = s0 > 0 && bytes[s0 - 1] == b'.';
                                r_slash_rx = !prev_dot && is_regex_kw(&bytes[s0..r]);
                                rnw = b'a';
                                continue;
                            }
                            if (rb == b'+' || rb == b'-') && r + 1 < n && bytes[r + 1] == rb {
                                r += 2;
                                rnw = rb;
                                continue;
                            }
                            match rb {
                                b'(' => {
                                    rdp += 1;
                                    r_slash_rx = true;
                                }
                                b')' => {
                                    if rdp == 0 {
                                        break;
                                    }
                                    rdp -= 1;
                                    r_slash_rx = false;
                                }
                                b'{' => {
                                    rdb += 1;
                                    r_slash_rx = true;
                                }
                                b'}' => {
                                    if rdb == 0 {
                                        break;
                                    }
                                    rdb -= 1;
                                    r_slash_rx = false;
                                }
                                b'[' => {
                                    rdk += 1;
                                    r_slash_rx = true;
                                }
                                b']' => {
                                    if rdk == 0 {
                                        break;
                                    }
                                    rdk -= 1;
                                    r_slash_rx = false;
                                }
                                b';' | b',' if rdp == 0 && rdb == 0 && rdk == 0 => break,
                                b'?' if rdp == 0 && rdb == 0 && rdk == 0 => {
                                    let nb = if r + 1 < n { bytes[r + 1] } else { 0 };
                                    let is_opt_chain =
                                        nb == b'.' && !(r + 2 < n && bytes[r + 2].is_ascii_digit());
                                    if !is_opt_chain && nb != b'?' && rnw != b'?' {
                                        inner_q += 1;
                                    }
                                    r_slash_rx = true;
                                }
                                b':' if rdp == 0 && rdb == 0 && rdk == 0 => {
                                    r_slash_rx = true;
                                    if inner_q > 0 {
                                        inner_q -= 1;
                                    } else {
                                        outer_colons_found += 1;
                                        if outer_colons_found >= unmatched_ternary_qmarks {
                                            return (RparenFollow::Arrow, true);
                                        }
                                    }
                                }
                                _ => {
                                    r_slash_rx = true;
                                }
                            }
                            rnw = rb;
                            r += 1;
                        }
                        return (RparenFollow::Other, false);
                    }
                    if qb == b'{' {
                        return (RparenFollow::Brace, true);
                    }
                    if matches!(qb, b';' | b',' | b'=' | b')' | b']' | b'}' | b'?' | b':') {
                        break;
                    }
                }
                just_closed_top_type_paren = false;
                match qb {
                    b'(' => tdp += 1,
                    b')' => {
                        tdp -= 1;
                        if tdp == 0 && tdb == 0 && tdk == 0 && tda == 0 {
                            just_closed_top_type_paren = true;
                        }
                    }
                    b'{' => tdb += 1,
                    b'}' => tdb -= 1,
                    b'[' => tdk += 1,
                    b']' => tdk -= 1,
                    b'<' => tda += 1,
                    b'>' if tda > 0 && pnw != b'=' => tda -= 1,
                    _ => {}
                }
                q_slash_rx = !matches!(qb, b')' | b']' | b'}');
                pnw = qb;
                q += 1;
            }
        }
        (RparenFollow::Other, false)
    };
    // ECMA-262 §13.4 (`UpdateExpression`): `++`/`--` ending at `idx` (`bytes[idx - 1] == bytes[idx]`)
    // is a POSTFIX operator (`LeftHandSideExpression [no LineTerminator here] ++/--`) ONLY when
    // preceded on the SAME line by a valid `LeftHandSideExpression` token (`]`, non-control `)`, or
    // non-keyword identifier/member property) — NEVER after `=>`, `=`, unary keywords, or a newline (`[R24-CRIT-I-01]`)!
    let is_js_postfix_inc_dec_at = |roles: &[ByteRole],
                                    idx: usize,
                                    in_await_ctx: bool,
                                    in_yield_ctx: bool|
     -> bool {
        let op_b = bytes[idx];
        if idx == 0 || roles[idx - 1] != ByteRole::LiveCode || bytes[idx - 1] != op_b {
            return false;
        }
        if idx >= 2 && roles[idx - 2] == ByteRole::LiveCode && bytes[idx - 2] == op_b {
            return false;
        }
        let prev_live_pos = |from_idx: usize| -> Option<usize> {
            let mut c = from_idx;
            while c > 0 {
                c -= 1;
                if roles[c] == ByteRole::Comment
                    || (roles[c] == ByteRole::LiveCode && bytes[c].is_ascii_whitespace())
                {
                    continue;
                }
                return Some(c);
            }
            None
        };
        let Some(pe) = prev_live_pos(idx - 1) else {
            return false;
        };
        if roles[pe] != ByteRole::LiveCode || has_js_line_term_between(bytes, pe, idx - 1) {
            return false;
        }
        match bytes[pe] {
            b']' => true,
            b')' => {
                let mut pd = 1usize;
                let mut q = pe;
                while q > 0 && pd > 0 {
                    q -= 1;
                    if roles[q] == ByteRole::LiveCode {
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
                let Some(ke) = prev_live_pos(q) else {
                    return true;
                };
                if roles[ke] != ByteRole::LiveCode || !is_ident_byte(bytes[ke]) {
                    return true;
                }
                let mut ks = ke;
                while ks > 0 && roles[ks - 1] == ByteRole::LiveCode && is_ident_byte(bytes[ks - 1])
                {
                    ks -= 1;
                }
                let after_dot = prev_live_pos(ks).is_some_and(|d| {
                    roles[d] == ByteRole::LiveCode
                        && bytes[d] == b'.'
                        && !(d >= 2
                            && roles[d - 1] == ByteRole::LiveCode
                            && bytes[d - 1] == b'.'
                            && roles[d - 2] == ByteRole::LiveCode
                            && bytes[d - 2] == b'.')
                });
                if after_dot {
                    return true;
                }
                if matches!(&bytes[ks..=ke], b"if" | b"while" | b"for" | b"with") {
                    return false;
                }
                if &bytes[ks..=ke] == b"await" {
                    if let Some(fe) = prev_live_pos(ks) {
                        if roles[fe] == ByteRole::LiveCode && is_ident_byte(bytes[fe]) {
                            let mut fs = fe;
                            while fs > 0
                                && roles[fs - 1] == ByteRole::LiveCode
                                && is_ident_byte(bytes[fs - 1])
                            {
                                fs -= 1;
                            }
                            let f_dot = prev_live_pos(fs).is_some_and(|d| {
                                roles[d] == ByteRole::LiveCode && bytes[d] == b'.'
                            });
                            if !f_dot && &bytes[fs..=fe] == b"for" {
                                return false;
                            }
                        }
                    }
                }
                true
            }
            _ if is_ident_byte(bytes[pe]) => {
                let mut ws = pe;
                while ws > 0 && roles[ws - 1] == ByteRole::LiveCode && is_ident_byte(bytes[ws - 1])
                {
                    ws -= 1;
                }
                if bytes[ws].is_ascii_digit() {
                    return false;
                }
                let after_dot = prev_live_pos(ws).is_some_and(|d| {
                    roles[d] == ByteRole::LiveCode
                        && bytes[d] == b'.'
                        && !(d >= 2
                            && roles[d - 1] == ByteRole::LiveCode
                            && bytes[d - 1] == b'.'
                            && roles[d - 2] == ByteRole::LiveCode
                            && bytes[d - 2] == b'.')
                });
                if after_dot {
                    true
                } else if &bytes[ws..=pe] == b"await" {
                    !in_await_ctx
                } else if &bytes[ws..=pe] == b"yield" {
                    !in_yield_ctx
                } else {
                    !matches!(
                        &bytes[ws..=pe],
                        b"return"
                            | b"throw"
                            | b"case"
                            | b"delete"
                            | b"void"
                            | b"typeof"
                            | b"new"
                            | b"in"
                            | b"instanceof"
                            | b"of"
                            | b"else"
                            | b"do"
                            | b"const"
                            | b"let"
                            | b"var"
                            | b"export"
                            | b"default"
                            | b"function"
                            | b"class"
                            | b"async"
                            | b"true"
                            | b"false"
                            | b"null"
                    )
                }
            }
            _ => false,
        }
    };
    let mut cs_interp_stack: Vec<CsInterpFrame> = Vec::new();
    let mut js_tmpl_brace_stack: Vec<usize> = Vec::new();
    let mut js_tmpl_open_stack: Vec<usize> = Vec::new();
    let mut js_closed_templates: std::collections::BTreeMap<usize, usize> =
        std::collections::BTreeMap::new();
    let mut js_tmpl_hole_open_braces: std::collections::BTreeSet<usize> =
        std::collections::BTreeSet::new();
    // `(open_brace_idx, kind, Option<JsScopeFlags>, base_pb_depth)`
    type JsBraceEntry = (usize, JsBraceKind, Option<JsScopeFlags>, usize);
    let mut js_brace_stack: Vec<JsBraceEntry> = Vec::new();
    let mut js_closed_braces: std::collections::BTreeMap<usize, JsBraceKind> =
        std::collections::BTreeMap::new();
    let mut js_closed_class_braces: std::collections::BTreeSet<usize> =
        std::collections::BTreeSet::new();
    let mut js_pb_depth: usize = 0;
    let mut js_concise_arrow_stack: Vec<JsConciseArrowFrame> = Vec::new();
    let mut i = 0usize;
    if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        roles[0] = ByteRole::Comment;
        roles[1] = ByteRole::Comment;
        roles[2] = ByteRole::Comment;
        i = 3;
    }
    while i < n {
        // Resume scanning inside an active JS template literal `` `...${...}...` `` when `brace_depth == 0`!
        if lang == SourceLang::Js && js_tmpl_brace_stack.last().copied() == Some(0) {
            if bytes[i] == b'\\' && i + 1 < n {
                roles[i] = ByteRole::Literal;
                roles[i + 1] = ByteRole::Literal;
                i += 2;
                continue;
            }
            if bytes[i] == b'$' && i + 1 < n && bytes[i + 1] == b'{' {
                roles[i] = ByteRole::Literal;
                roles[i + 1] = ByteRole::Literal;
                js_tmpl_hole_open_braces.insert(i + 1);
                js_brace_stack.push((i + 1, JsBraceKind::TemplateHole, None, js_pb_depth));
                *js_tmpl_brace_stack.last_mut().unwrap() = 1;
                i += 2;
                continue;
            }
            roles[i] = ByteRole::Literal;
            if bytes[i] == b'`' {
                js_tmpl_brace_stack.pop();
                if let Some(open_bt) = js_tmpl_open_stack.pop() {
                    js_closed_templates.insert(i, open_bt);
                }
            }
            i += 1;
            continue;
        }

        // Handle C# interpolation format specifier `:...}` BEFORE `//`, `/*`, `'`, or `"`!
        if let Some(frame) = cs_interp_stack.last().copied() {
            if frame.in_format_spec {
                if !frame.is_verbatim && frame.raw_quotes == 0 && bytes[i] == b'\\' && i + 1 < n {
                    roles[i] = ByteRole::Literal;
                    roles[i + 1] = ByteRole::Literal;
                    i += 2;
                    continue;
                }
                if bytes[i] == b'}' {
                    let mut run = 0usize;
                    while i + run < n && bytes[i + run] == b'}' {
                        run += 1;
                    }
                    if frame.raw_quotes == 0 && run >= 2 {
                        roles[i] = ByteRole::Literal;
                        roles[i + 1] = ByteRole::Literal;
                        i += 2;
                        continue;
                    }
                    if run >= frame.dollar_cnt {
                        for r in &mut roles[i..i + frame.dollar_cnt] {
                            *r = ByteRole::Literal;
                        }
                        let top = cs_interp_stack.last_mut().unwrap();
                        top.in_format_spec = false;
                        top.brace_depth = 0;
                        top.paren_depth = 0;
                        i += frame.dollar_cnt;
                        continue;
                    }
                    for r in &mut roles[i..i + run] {
                        *r = ByteRole::Literal;
                    }
                    i += run;
                    continue;
                }
                roles[i] = ByteRole::Literal;
                i += 1;
                continue;
            }
        }

        // Resume scanning inside an active C# interpolated string body whenever `brace_depth == 0`!
        if let Some(frame) = cs_interp_stack.last().copied() {
            if frame.brace_depth == 0 {
                if frame.raw_quotes >= 3 {
                    if bytes[i] == b'{' {
                        let mut run = 0usize;
                        while i + run < n && bytes[i + run] == b'{' {
                            run += 1;
                        }
                        for r in &mut roles[i..i + run] {
                            *r = ByteRole::Literal;
                        }
                        if run >= frame.dollar_cnt {
                            let top = cs_interp_stack.last_mut().unwrap();
                            top.brace_depth = 1;
                            top.paren_depth = 0;
                            top.in_format_spec = false;
                        }
                        i += run;
                        continue;
                    }
                    if bytes[i] == b'"' {
                        let mut run = 0usize;
                        while i + run < n && bytes[i + run] == b'"' {
                            roles[i + run] = ByteRole::Literal;
                            run += 1;
                        }
                        i += run;
                        if run >= frame.raw_quotes {
                            cs_interp_stack.pop();
                        }
                        continue;
                    }
                    roles[i] = ByteRole::Literal;
                    i += 1;
                    continue;
                } else if frame.is_verbatim {
                    if bytes[i] == b'{' {
                        if i + 1 < n && bytes[i + 1] == b'{' {
                            roles[i] = ByteRole::Literal;
                            roles[i + 1] = ByteRole::Literal;
                            i += 2;
                            continue;
                        }
                        roles[i] = ByteRole::Literal;
                        let top = cs_interp_stack.last_mut().unwrap();
                        top.brace_depth = 1;
                        top.paren_depth = 0;
                        top.in_format_spec = false;
                        i += 1;
                        continue;
                    }
                    roles[i] = ByteRole::Literal;
                    if bytes[i] == b'"' {
                        if i + 1 < n && bytes[i + 1] == b'"' {
                            roles[i + 1] = ByteRole::Literal;
                            i += 2;
                            continue;
                        }
                        cs_interp_stack.pop();
                        i += 1;
                        continue;
                    }
                    i += 1;
                    continue;
                } else {
                    if bytes[i] == b'\\' && i + 1 < n {
                        roles[i] = ByteRole::Literal;
                        roles[i + 1] = ByteRole::Literal;
                        i += 2;
                        continue;
                    }
                    if bytes[i] == b'{' {
                        if i + 1 < n && bytes[i + 1] == b'{' {
                            roles[i] = ByteRole::Literal;
                            roles[i + 1] = ByteRole::Literal;
                            i += 2;
                            continue;
                        }
                        roles[i] = ByteRole::Literal;
                        let top = cs_interp_stack.last_mut().unwrap();
                        top.brace_depth = 1;
                        top.paren_depth = 0;
                        top.in_format_spec = false;
                        i += 1;
                        continue;
                    }
                    roles[i] = ByteRole::Literal;
                    if bytes[i] == b'"' {
                        cs_interp_stack.pop();
                    }
                    i += 1;
                    continue;
                }
            }
        }

        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < n {
                // ISO C++20 Phase-2 `\[ \t\x0B\x0C]*\r?\n` (WG21 P2223R2) line continuation extends `//` single-line comments!
                if lang == SourceLang::Cpp20 && bytes[i] == b'\\' {
                    let mut k = i + 1;
                    while k < n && matches!(bytes[k], b' ' | b'\t' | 0x0B | 0x0C) {
                        k += 1;
                    }
                    if k < n && bytes[k] == b'\n' {
                        for r in &mut roles[i..=k] {
                            *r = ByteRole::Comment;
                        }
                        i = k + 1;
                        continue;
                    }
                    if k + 1 < n && bytes[k] == b'\r' && bytes[k + 1] == b'\n' {
                        for r in &mut roles[i..=k + 1] {
                            *r = ByteRole::Comment;
                        }
                        i = k + 2;
                        continue;
                    }
                }
                // Break `//` comment on LF, CR, NEL `U+0085` (`0xC2 0x85`), LS `U+2028`, or PS `U+2029`!
                if bytes[i] == b'\n'
                    || bytes[i] == b'\r'
                    || (i + 1 < n && bytes[i] == 0xC2 && bytes[i + 1] == 0x85)
                    || (i + 2 < n
                        && bytes[i] == 0xE2
                        && bytes[i + 1] == 0x80
                        && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9))
                {
                    break;
                }
                roles[i] = ByteRole::Comment;
                i += 1;
            }
            continue;
        }
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            roles[i] = ByteRole::Comment;
            roles[i + 1] = ByteRole::Comment;
            i += 2;
            let mut closed_c = false;
            while i < n {
                if i + 1 < n && bytes[i + 1] == b'/' && bytes[i] == b'*' {
                    roles[i] = ByteRole::Comment;
                    roles[i + 1] = ByteRole::Comment;
                    closed_c = true;
                    i += 2;
                    break;
                }
                roles[i] = ByteRole::Comment;
                i += 1;
            }
            if !closed_c {
                had_unclosed_lit = true;
            }
            continue;
        }
        // `[R30-A-CRIT-03]` Vector 2: ECMA-262 Annex B.1.1 HTML-like comments (`<!--` and line-start `-->`)!
        // Valid ONLY in Classic Script (`!js_file_is_esm`); in ES Modules (`js_file_is_esm`), `<!--` is a hard SyntaxError!
        if lang == SourceLang::Js && i + 3 < n && &bytes[i..i + 4] == b"<!--" {
            if js_file_is_esm {
                had_unclosed_lit = true;
            } else {
                while i < n {
                    if bytes[i] == b'\n'
                        || bytes[i] == b'\r'
                        || (i + 2 < n
                            && bytes[i] == 0xE2
                            && bytes[i + 1] == 0x80
                            && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9))
                    {
                        break;
                    }
                    roles[i] = ByteRole::Comment;
                    i += 1;
                }
                continue;
            }
        }
        if lang == SourceLang::Js && i + 2 < n && &bytes[i..i + 3] == b"-->" {
            let mut k = i;
            let at_line_start = loop {
                if k == 0 {
                    break true;
                }
                k -= 1;
                if bytes[k] == b'\n' || bytes[k] == b'\r' {
                    break true;
                }
                if k >= 2
                    && bytes[k - 2] == 0xE2
                    && bytes[k - 1] == 0x80
                    && (bytes[k] == 0xA8 || bytes[k] == 0xA9)
                {
                    break true;
                }
                if roles[k] == ByteRole::Comment
                    || (roles[k] == ByteRole::LiveCode && bytes[k].is_ascii_whitespace())
                {
                    continue;
                }
                break false;
            };
            if at_line_start {
                if js_file_is_esm {
                    // `[R31-A-CRIT-01]`: Line-start `-->` is an Annex B HTML close comment — illegal in ES Modules!
                    had_unclosed_lit = true;
                } else {
                    while i < n {
                        if bytes[i] == b'\n'
                            || bytes[i] == b'\r'
                            || (i + 2 < n
                                && bytes[i] == 0xE2
                                && bytes[i + 1] == 0x80
                                && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9))
                        {
                            break;
                        }
                        roles[i] = ByteRole::Comment;
                        i += 1;
                    }
                    continue;
                }
            }
        }

        // Maintain JS concise expression-bodied arrow frames (`async () => expr` vs `() => expr`)
        if lang == SourceLang::Js && !bytes[i].is_ascii_whitespace() {
            if bytes[i] == b'}' {
                while js_concise_arrow_stack
                    .last()
                    .is_some_and(|f| f.base_brace_len >= js_brace_stack.len())
                {
                    js_concise_arrow_stack.pop();
                }
            } else if bytes[i] == b')' || bytes[i] == b']' {
                while js_concise_arrow_stack
                    .last()
                    .is_some_and(|f| f.base_pb_depth >= js_pb_depth)
                {
                    js_concise_arrow_stack.pop();
                }
            } else if bytes[i] == b';' || bytes[i] == b',' {
                while js_concise_arrow_stack.last().is_some_and(|f| {
                    f.base_brace_len == js_brace_stack.len() && f.base_pb_depth == js_pb_depth
                }) {
                    js_concise_arrow_stack.pop();
                }
            } else if bytes[i] == b'?' {
                let next_b = if i + 1 < n { bytes[i + 1] } else { 0 };
                let prev_b = if i > 0 && roles[i - 1] == ByteRole::LiveCode {
                    bytes[i - 1]
                } else {
                    0
                };
                let is_opt_chain = next_b == b'.' && !(i + 2 < n && bytes[i + 2].is_ascii_digit());
                if !is_opt_chain && next_b != b'?' && prev_b != b'?' {
                    if let Some(top) = js_concise_arrow_stack.last_mut() {
                        if top.base_brace_len == js_brace_stack.len()
                            && top.base_pb_depth == js_pb_depth
                        {
                            top.ternary_depth += 1;
                        }
                    }
                }
            } else if bytes[i] == b':' {
                let next_b = if i + 1 < n { bytes[i + 1] } else { 0 };
                let prev_b = if i > 0 && roles[i - 1] == ByteRole::LiveCode {
                    bytes[i - 1]
                } else {
                    0
                };
                if next_b != b':' && prev_b != b':' {
                    // Check if this `:` is an arrow return-type colon `(...): RetType =>` (`[R14-CRIT-I-01]` `I-POC-1D`)!
                    let mut is_arrow_ret_colon = false;
                    let mut pcur = i;
                    let prev_lv = loop {
                        if pcur == 0 {
                            break None;
                        }
                        pcur -= 1;
                        if roles[pcur] == ByteRole::Comment
                            || (roles[pcur] == ByteRole::LiveCode
                                && bytes[pcur].is_ascii_whitespace())
                        {
                            continue;
                        }
                        break Some(pcur);
                    };
                    if let Some(rp) = prev_lv {
                        if roles[rp] == ByteRole::LiveCode && bytes[rp] == b')' {
                            let mut pd = 1usize;
                            let mut lp = rp;
                            while lp > 0 && pd > 0 {
                                lp -= 1;
                                if roles[lp] == ByteRole::LiveCode {
                                    if bytes[lp] == b')' {
                                        pd += 1;
                                    } else if bytes[lp] == b'(' {
                                        pd -= 1;
                                    }
                                }
                            }
                            if pd == 0 {
                                let tern_cnt = count_unmatched_ternary_qmarks_before(&roles, lp)
                                    .max(
                                        js_concise_arrow_stack
                                            .last()
                                            .filter(|f| {
                                                f.base_brace_len == js_brace_stack.len()
                                                    && f.base_pb_depth == js_pb_depth
                                            })
                                            .map_or(0, |f| f.ternary_depth),
                                    );
                                let obj_cls = match js_brace_stack.last().copied() {
                                    Some((_, JsBraceKind::ExprValue, None, epb))
                                        if js_pb_depth == epb =>
                                    {
                                        (true, false)
                                    }
                                    Some((_, _, Some(JsScopeFlags::ClassBody), epb))
                                        if js_pb_depth == epb =>
                                    {
                                        (false, true)
                                    }
                                    _ => (false, false),
                                };
                                let encl_ay = {
                                    let b_ay =
                                        js_brace_stack.iter().rev().find_map(|(bp0, _, fl, _)| {
                                            match *fl {
                                                Some(JsScopeFlags::FnOrArrow(ia, ig)) => {
                                                    Some((*bp0, (ia, ig)))
                                                }
                                                Some(JsScopeFlags::ClassBody) => {
                                                    Some((*bp0, (false, false)))
                                                }
                                                None => None,
                                            }
                                        });
                                    let c_ay = js_concise_arrow_stack
                                        .last()
                                        .map(|f| (f.arrow_pos, (f.is_async, false)));
                                    match (b_ay, c_ay) {
                                        (Some((bp0, b0)), Some((ap0, c0))) => {
                                            if ap0 > bp0 {
                                                c0
                                            } else {
                                                b0
                                            }
                                        }
                                        (Some((_, b0)), None) => b0,
                                        (None, Some((_, c0))) => c0,
                                        (None, None) => (js_file_is_esm, false),
                                    }
                                };
                                if classify_rparen_follow(&roles, lp, tern_cnt, obj_cls, encl_ay)
                                    == (RparenFollow::Arrow, true)
                                {
                                    is_arrow_ret_colon = true;
                                }
                            }
                        }
                    }
                    if !is_arrow_ret_colon {
                        while js_concise_arrow_stack.last().is_some_and(|f| {
                            f.base_brace_len == js_brace_stack.len()
                                && f.base_pb_depth == js_pb_depth
                                && f.ternary_depth == 0
                        }) {
                            js_concise_arrow_stack.pop();
                        }
                        if let Some(top) = js_concise_arrow_stack.last_mut() {
                            if top.base_brace_len == js_brace_stack.len()
                                && top.base_pb_depth == js_pb_depth
                                && top.ternary_depth > 0
                            {
                                top.ternary_depth -= 1;
                            }
                        }
                    }
                }
            } else if js_concise_arrow_stack.last().is_some_and(|f| {
                f.base_brace_len == js_brace_stack.len()
                    && f.base_pb_depth == js_pb_depth
                    && f.ternary_depth == 0
            }) {
                // Full ECMAScript ASI check across line terminators for concise arrow bodies (`[R12-CRIT-R-02]`)!
                let mut pcur = i;
                let prev_lv = loop {
                    if pcur == 0 {
                        break None;
                    }
                    pcur -= 1;
                    if roles[pcur] == ByteRole::Comment
                        || (roles[pcur] == ByteRole::LiveCode && bytes[pcur].is_ascii_whitespace())
                    {
                        continue;
                    }
                    break Some(pcur);
                };
                if let Some(pl) = prev_lv {
                    if has_js_line_term_between(bytes, pl, i) {
                        let top_async = js_concise_arrow_stack.last().unwrap().is_async;
                        let prev_can_end_expr = if roles[pl] == ByteRole::Literal {
                            true
                        } else if roles[pl] != ByteRole::LiveCode {
                            false
                        } else {
                            match bytes[pl] {
                                b')' | b']' | b'}' => true,
                                b'.' if pl > 0
                                    && roles[pl - 1] == ByteRole::LiveCode
                                    && bytes[pl - 1].is_ascii_digit() =>
                                {
                                    true
                                }
                                b'+' | b'-'
                                    if is_js_postfix_inc_dec_at(&roles, pl, top_async, false) =>
                                {
                                    true
                                }
                                _ if is_ident_byte(bytes[pl]) => {
                                    let mut wks = pl;
                                    while wks > 0
                                        && roles[wks - 1] == ByteRole::LiveCode
                                        && is_ident_byte(bytes[wks - 1])
                                    {
                                        wks -= 1;
                                    }
                                    let mut dc = wks;
                                    let after_dot = loop {
                                        if dc == 0 {
                                            break false;
                                        }
                                        dc -= 1;
                                        if roles[dc] == ByteRole::Comment
                                            || (roles[dc] == ByteRole::LiveCode
                                                && bytes[dc].is_ascii_whitespace())
                                        {
                                            continue;
                                        }
                                        if roles[dc] == ByteRole::LiveCode && bytes[dc] == b'.' {
                                            let sp = dc >= 2
                                                && roles[dc - 1] == ByteRole::LiveCode
                                                && bytes[dc - 1] == b'.'
                                                && roles[dc - 2] == ByteRole::LiveCode
                                                && bytes[dc - 2] == b'.';
                                            break !sp;
                                        }
                                        break false;
                                    };
                                    if after_dot {
                                        true
                                    } else if &bytes[wks..=pl] == b"await" {
                                        !top_async
                                    } else {
                                        !matches!(
                                            &bytes[wks..=pl],
                                            b"typeof"
                                                | b"void"
                                                | b"delete"
                                                | b"new"
                                                | b"in"
                                                | b"instanceof"
                                                | b"of"
                                                | b"class"
                                                | b"function"
                                                | b"extends"
                                        )
                                    }
                                }
                                _ => false,
                            }
                        };
                        let cur_continues_expr = match bytes[i] {
                            b'.' | b'(' | b'[' | b'`' | b',' | b';' | b'?' | b':' | b'*' | b'/'
                            | b'%' | b'&' | b'|' | b'^' | b'=' | b'<' | b'>' => true,
                            b'!' => i + 1 < n && bytes[i + 1] == b'=',
                            b'+' => !(i + 1 < n && bytes[i + 1] == b'+'),
                            b'-' => !(i + 1 < n && bytes[i + 1] == b'-'),
                            _ if is_ident_byte(bytes[i]) => {
                                let mut ke = i;
                                while ke < n && is_ident_byte(bytes[ke]) {
                                    ke += 1;
                                }
                                matches!(&bytes[i..ke], b"in" | b"instanceof" | b"extends")
                            }
                            _ => false,
                        };
                        if prev_can_end_expr && !cur_continues_expr {
                            while js_concise_arrow_stack.last().is_some_and(|f| {
                                pl >= f.arrow_pos + 2
                                    && f.base_brace_len == js_brace_stack.len()
                                    && f.base_pb_depth == js_pb_depth
                                    && f.ternary_depth == 0
                            }) {
                                js_concise_arrow_stack.pop();
                            }
                        }
                    }
                }
            }
        }

        // Track `{`/`}` inside JS (both top-level and inside `${...}` template holes) onto `js_brace_stack`!
        if lang == SourceLang::Js && (bytes[i] == b'{' || bytes[i] == b'}') {
            if bytes[i] == b'}' {
                if let Some(tdepth) = js_tmpl_brace_stack.last_mut() {
                    if *tdepth > 0 {
                        *tdepth -= 1;
                        if *tdepth == 0 {
                            roles[i] = ByteRole::Literal;
                            let _ = js_brace_stack.pop();
                            i += 1;
                            continue;
                        }
                    }
                }
                let (popped_kind, popped_is_cls) = js_brace_stack
                    .pop()
                    .map(|(_, k, fl, _)| (k, fl == Some(JsScopeFlags::ClassBody)))
                    .unwrap_or((JsBraceKind::StatementOrDecl, false));
                js_closed_braces.insert(i, popped_kind);
                if popped_is_cls {
                    js_closed_class_braces.insert(i);
                }
                i += 1;
                continue;
            }
            // `bytes[i] == b'{'`: classify `{` onto `js_brace_stack` forward!
            if let Some(tdepth) = js_tmpl_brace_stack.last_mut() {
                if *tdepth > 0 {
                    *tdepth += 1;
                }
            }
            let prev_live_before_b = |start_idx: usize| -> Option<usize> {
                let mut cur = start_idx;
                while cur > 0 {
                    cur -= 1;
                    if roles[cur] == ByteRole::Comment
                        || (roles[cur] == ByteRole::LiveCode && bytes[cur].is_ascii_whitespace())
                    {
                        continue;
                    }
                    return Some(cur);
                }
                None
            };
            let is_member_dot_b = |ident_start: usize| -> bool {
                if let Some(d) = prev_live_before_b(ident_start) {
                    if roles[d] == ByteRole::LiveCode && bytes[d] == b'.' {
                        let is_spread = d >= 2
                            && roles[d - 1] == ByteRole::LiveCode
                            && bytes[d - 1] == b'.'
                            && roles[d - 2] == ByteRole::LiveCode
                            && bytes[d - 2] == b'.';
                        return !is_spread;
                    }
                }
                false
            };
            let enclosing_entry = js_brace_stack.last().copied();
            let enclosing_pb = enclosing_entry.map(|(_, _, _, pb)| pb).unwrap_or(0);
            let enclosing_kind = enclosing_entry.map(|(_, k, _, _)| k);
            let in_stmt_container = js_pb_depth == enclosing_pb
                && matches!(
                    enclosing_kind,
                    None | Some(JsBraceKind::StatementOrDecl | JsBraceKind::ArrowBody)
                );
            let cur_in_await_ctx = {
                let bfn = js_brace_stack
                    .iter()
                    .rev()
                    .find_map(|(bp0, _, fl, _)| match *fl {
                        Some(JsScopeFlags::FnOrArrow(ia, _)) => Some((*bp0, ia)),
                        Some(JsScopeFlags::ClassBody) => Some((*bp0, false)),
                        None => None,
                    });
                let cfn = js_concise_arrow_stack
                    .last()
                    .map(|f| (f.arrow_pos, f.is_async));
                match (bfn, cfn) {
                    (Some((bp0, ia)), Some((ap0, ca))) => {
                        if ap0 > bp0 {
                            ca
                        } else {
                            ia
                        }
                    }
                    (Some((_, ia)), None) => ia,
                    (None, Some((_, ca))) => ca,
                    (None, None) => js_file_is_esm,
                }
            };
            let is_stmt_boundary_at = |opt_idx: Option<usize>, next_idx: usize| -> bool {
                match opt_idx {
                    None => in_stmt_container,
                    Some(fp) if js_tmpl_hole_open_braces.contains(&fp) => false,
                    Some(fp) if roles[fp] != ByteRole::LiveCode => in_stmt_container,
                    Some(fp) => match bytes[fp] {
                        b';' => in_stmt_container,
                        b'{' => in_stmt_container,
                        b'}' => match js_closed_braces.get(&fp).copied() {
                            Some(JsBraceKind::StatementOrDecl) => in_stmt_container,
                            Some(JsBraceKind::ArrowBody | JsBraceKind::ExprValue) => {
                                in_stmt_container && has_js_line_term_between(bytes, fp, next_idx)
                            }
                            _ => false,
                        },
                        b')' | b']' => {
                            in_stmt_container && has_js_line_term_between(bytes, fp, next_idx)
                        }
                        b'.' if fp > 0
                            && roles[fp - 1] == ByteRole::LiveCode
                            && bytes[fp - 1].is_ascii_digit() =>
                        {
                            in_stmt_container && has_js_line_term_between(bytes, fp, next_idx)
                        }
                        b'+' | b'-'
                            if is_js_postfix_inc_dec_at(&roles, fp, cur_in_await_ctx, false) =>
                        {
                            in_stmt_container && has_js_line_term_between(bytes, fp, next_idx)
                        }
                        _ if is_ident_byte(bytes[fp])
                            && in_stmt_container
                            && has_js_line_term_between(bytes, fp, next_idx) =>
                        {
                            let mut wks = fp;
                            while wks > 0
                                && roles[wks - 1] == ByteRole::LiveCode
                                && is_ident_byte(bytes[wks - 1])
                            {
                                wks -= 1;
                            }
                            if is_member_dot_b(wks) {
                                true
                            } else if &bytes[wks..=fp] == b"await" {
                                !cur_in_await_ctx
                            } else {
                                !matches!(
                                    &bytes[wks..=fp],
                                    b"typeof"
                                        | b"void"
                                        | b"delete"
                                        | b"new"
                                        | b"in"
                                        | b"instanceof"
                                        | b"of"
                                        | b"export"
                                        | b"default"
                                        | b"function"
                                        | b"class"
                                        | b"const"
                                        | b"let"
                                        | b"var"
                                        | b"case"
                                        | b"throw"
                                        | b"do"
                                        | b"else"
                                        | b"try"
                                        | b"finally"
                                        | b"catch"
                                        | b"static"
                                        | b"get"
                                        | b"set"
                                        | b"extends"
                                )
                            }
                        }
                        _ => false,
                    },
                }
            };
            // Helper: check `[export [default]] class [Name] [extends ...]` at current depth (`[R25-A-CRIT-06]`)
            let check_class_header_b = |end_idx: usize| -> Option<JsBraceKind> {
                // `[R27-A-CRIT-03]` Vector A & `[R28-A-CRIT-03]` / `[R28-B-CRIT-04]`:
                // `{` immediately after an un-dotted prefix keyword (`extends`, `new`, `typeof`, `void`, `delete`, etc.)
                // in `class C extends new { ... }.x {}` is ALWAYS an object-literal expression, NEVER the `ClassBody`!
                if roles[end_idx] == ByteRole::LiveCode && is_ident_byte(bytes[end_idx]) {
                    let mut ws = end_idx;
                    while ws > 0
                        && roles[ws - 1] == ByteRole::LiveCode
                        && is_ident_byte(bytes[ws - 1])
                    {
                        ws -= 1;
                    }
                    if !is_member_dot_b(ws)
                        && matches!(
                            &bytes[ws..=end_idx],
                            b"extends"
                                | b"new"
                                | b"typeof"
                                | b"void"
                                | b"delete"
                                | b"await"
                                | b"yield"
                                | b"return"
                                | b"throw"
                                | b"case"
                                | b"in"
                                | b"instanceof"
                        )
                    {
                        return None;
                    }
                }
                let mut dp = 0i32;
                let mut db = 0i32;
                let mut dk = 0i32;
                let mut closed_class_bodies_at_top = 0usize;
                let mut cur = end_idx + 1;
                while cur > 0 {
                    cur -= 1;
                    // `[R26-CRIT-I-02]`: Jump atomically across any closed template literal `` `...${...}...` ``
                    // so braces/classes inside template holes never increment `closed_class_bodies_at_top`!
                    if let Some(&open_bt) = js_closed_templates.get(&cur) {
                        cur = open_bt;
                        continue;
                    }
                    if roles[cur] != ByteRole::LiveCode {
                        continue;
                    }
                    let cb = bytes[cur];
                    match cb {
                        b')' => dp += 1,
                        b'(' => {
                            if dp == 0 {
                                break;
                            }
                            dp -= 1;
                        }
                        b'}' => {
                            if dp == 0 && db == 0 && dk == 0 {
                                if js_closed_class_braces.contains(&cur) {
                                    closed_class_bodies_at_top += 1;
                                } else if js_closed_braces.get(&cur)
                                    == Some(&JsBraceKind::StatementOrDecl)
                                {
                                    break;
                                }
                            }
                            db += 1;
                        }
                        b'{' => {
                            if db == 0 {
                                break;
                            }
                            db -= 1;
                        }
                        b']' => dk += 1,
                        b'[' => {
                            if dk == 0 {
                                break;
                            }
                            dk -= 1;
                        }
                        b';' | b'=' | b',' | b'?' | b':' | b'+' | b'-' | b'*' | b'/' | b'%'
                        | b'!' | b'&' | b'|' | b'^'
                            if dp == 0 && db == 0 && dk == 0 =>
                        {
                            break;
                        }
                        _ if dp == 0 && db == 0 && dk == 0 && is_ident_byte(cb) => {
                            let we = cur;
                            while cur > 0
                                && roles[cur - 1] == ByteRole::LiveCode
                                && is_ident_byte(bytes[cur - 1])
                            {
                                cur -= 1;
                            }
                            let kw_slice = &bytes[cur..=we];
                            if !is_member_dot_b(cur)
                                && matches!(
                                    kw_slice,
                                    b"try" | b"do" | b"else" | b"finally" | b"return" | b"throw"
                                )
                            {
                                break;
                            }
                            if !is_member_dot_b(cur) && kw_slice == b"class" {
                                if closed_class_bodies_at_top > 0 {
                                    closed_class_bodies_at_top -= 1;
                                    continue;
                                }
                                let mut cstart = cur;
                                for _ in 0..2 {
                                    if let Some(pe) = prev_live_before_b(cstart) {
                                        if roles[pe] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[pe])
                                        {
                                            let mut ps = pe;
                                            while ps > 0
                                                && roles[ps - 1] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[ps - 1])
                                            {
                                                ps -= 1;
                                            }
                                            let pw = &bytes[ps..=pe];
                                            if pw == b"export" {
                                                return Some(JsBraceKind::StatementOrDecl);
                                            } else if pw == b"default" {
                                                cstart = ps;
                                            } else {
                                                break;
                                            }
                                        }
                                    }
                                }
                                return Some(
                                    if is_stmt_boundary_at(prev_live_before_b(cstart), cstart) {
                                        JsBraceKind::StatementOrDecl
                                    } else {
                                        JsBraceKind::ExprValue
                                    },
                                );
                            }
                        }
                        _ => {}
                    }
                }
                None
            };
            let mut fn_scope_flags: Option<JsScopeFlags> = None;
            let brace_kind = match prev_live_before_b(i) {
                None => JsBraceKind::StatementOrDecl,
                Some(bp) if js_tmpl_hole_open_braces.contains(&bp) => JsBraceKind::ExprValue,
                Some(bp) if roles[bp] != ByteRole::LiveCode => {
                    if let Some(ck) = check_class_header_b(bp) {
                        fn_scope_flags = Some(JsScopeFlags::ClassBody);
                        ck
                    } else if in_stmt_container && has_js_line_term_between(bytes, bp, i) {
                        JsBraceKind::StatementOrDecl
                    } else {
                        JsBraceKind::ExprValue
                    }
                }
                Some(bp)
                    if bytes[bp] == b'>'
                        && bp > 0
                        && roles[bp - 1] == ByteRole::LiveCode
                        && bytes[bp - 1] == b'=' =>
                {
                    // Check whether arrow `=> {` is `async (...) [: Ret] => {` or `async x => {`!
                    let mut arrow_async = false;
                    if let Some(abp) = prev_live_before_b(bp - 1) {
                        // Scan back across optional `: RetType` or `(...)` or single ident parameter
                        let mut acur = abp;
                        let mut dp = 0i32;
                        let mut db = 0i32;
                        let mut dk = 0i32;
                        let mut da = 0i32;
                        loop {
                            if roles[acur] == ByteRole::LiveCode {
                                match bytes[acur] {
                                    b')' => dp += 1,
                                    b'(' => {
                                        if dp > 0 {
                                            dp -= 1;
                                            if dp == 0 && db == 0 && dk == 0 && da == 0 {
                                                if let Some(pe) = prev_live_before_b(acur) {
                                                    if roles[pe] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[pe])
                                                    {
                                                        let mut ps = pe;
                                                        while ps > 0
                                                            && roles[ps - 1] == ByteRole::LiveCode
                                                            && is_ident_byte(bytes[ps - 1])
                                                        {
                                                            ps -= 1;
                                                        }
                                                        if !is_member_dot_b(ps)
                                                            && &bytes[ps..=pe] == b"async"
                                                            && !has_js_line_term_between(
                                                                bytes, pe, acur,
                                                            )
                                                        {
                                                            arrow_async = true;
                                                        }
                                                    }
                                                }
                                                break;
                                            }
                                        } else {
                                            break;
                                        }
                                    }
                                    b'}' => db += 1,
                                    b'{' => {
                                        if db == 0 {
                                            break;
                                        }
                                        db -= 1;
                                    }
                                    b']' => dk += 1,
                                    b'[' => {
                                        if dk == 0 {
                                            break;
                                        }
                                        dk -= 1;
                                    }
                                    b'>' if dp == 0 && db == 0 && dk == 0 => {
                                        if acur > 0
                                            && roles[acur - 1] == ByteRole::LiveCode
                                            && bytes[acur - 1] == b'='
                                        {
                                            break;
                                        }
                                        da += 1;
                                    }
                                    b'<' if dp == 0 && db == 0 && dk == 0 => {
                                        if da > 0 {
                                            da -= 1;
                                        } else {
                                            break;
                                        }
                                    }
                                    b':' if dp == 0 && db == 0 && dk == 0 => {
                                        da = 0;
                                    }
                                    b';' | b'=' | b',' if dp == 0 && db == 0 && dk == 0 => break,
                                    _ if dp == 0
                                        && db == 0
                                        && dk == 0
                                        && da == 0
                                        && acur == abp
                                        && is_ident_byte(bytes[acur]) =>
                                    {
                                        // Single-ident arrow `async x => {` OR `: RetType => {` (`[R27-A-CRIT-03]` Vector C)!
                                        let mut ps = acur;
                                        while ps > 0
                                            && roles[ps - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[ps - 1])
                                        {
                                            ps -= 1;
                                        }
                                        if let Some(pe2) = prev_live_before_b(ps) {
                                            if roles[pe2] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[pe2])
                                            {
                                                let mut ps2 = pe2;
                                                while ps2 > 0
                                                    && roles[ps2 - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[ps2 - 1])
                                                {
                                                    ps2 -= 1;
                                                }
                                                if !is_member_dot_b(ps2)
                                                    && &bytes[ps2..=pe2] == b"async"
                                                    && !has_js_line_term_between(bytes, pe2, ps)
                                                {
                                                    arrow_async = true;
                                                }
                                                break;
                                            } else if roles[pe2] == ByteRole::LiveCode
                                                && matches!(
                                                    bytes[pe2],
                                                    b':' | b'|' | b'&' | b'>' | b']'
                                                )
                                            {
                                                acur = ps;
                                            } else {
                                                break;
                                            }
                                        } else {
                                            break;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if acur == 0 {
                                break;
                            }
                            acur -= 1;
                        }
                    }
                    fn_scope_flags = Some(JsScopeFlags::FnOrArrow(arrow_async, false));
                    JsBraceKind::ArrowBody
                }
                Some(bp) if bytes[bp] == b';' => JsBraceKind::StatementOrDecl,
                Some(bp) if bytes[bp] == b'{' => {
                    if in_stmt_container {
                        JsBraceKind::StatementOrDecl
                    } else {
                        JsBraceKind::ExprValue
                    }
                }
                Some(bp) if bytes[bp] == b'}' => {
                    if is_stmt_boundary_at(Some(bp), i) {
                        JsBraceKind::StatementOrDecl
                    } else {
                        JsBraceKind::ExprValue
                    }
                }
                Some(bp) => {
                    // 1) Check `)` or `: <RetType>` after `)` for control headers & `[export [default]] [async] function [*]`
                    let find_colon_rparen_b = |end_idx: usize| -> Option<(usize, bool)> {
                        if bytes[end_idx] == b')' {
                            return Some((end_idx, false));
                        }
                        let mut dp = 0i32;
                        let mut db = 0i32;
                        let mut dk = 0i32;
                        let mut da = 0i32;
                        let mut cur = end_idx + 1;
                        while cur > 0 {
                            cur -= 1;
                            if roles[cur] != ByteRole::LiveCode {
                                if roles[cur] == ByteRole::Comment {
                                    continue;
                                }
                                return None;
                            }
                            let cb = bytes[cur];
                            if cb.is_ascii_whitespace() {
                                continue;
                            }
                            match cb {
                                b')' => dp += 1,
                                b'(' => {
                                    if dp == 0 {
                                        return None;
                                    }
                                    dp -= 1;
                                }
                                b'}' => db += 1,
                                b'{' => {
                                    if db == 0 {
                                        return None;
                                    }
                                    db -= 1;
                                }
                                b']' => dk += 1,
                                b'[' => {
                                    if dk == 0 {
                                        return None;
                                    }
                                    dk -= 1;
                                }
                                b'>' => {
                                    if cur > 0
                                        && roles[cur - 1] == ByteRole::LiveCode
                                        && bytes[cur - 1] == b'='
                                    {
                                        cur -= 1;
                                    } else {
                                        da += 1;
                                    }
                                }
                                b'<' => {
                                    if da > 0 {
                                        da -= 1;
                                    } else {
                                        return None;
                                    }
                                }
                                b':' if dp == 0
                                    && db == 0
                                    && dk == 0
                                    && da == 0
                                    && cur < end_idx
                                    && count_unmatched_ternary_qmarks_before(&roles, cur) == 0 =>
                                {
                                    if let Some(rp) = prev_live_before_b(cur) {
                                        if roles[rp] == ByteRole::LiveCode && bytes[rp] == b')' {
                                            return Some((rp, true));
                                        }
                                    }
                                    return None;
                                }
                                b';' if db == 0 => return None,
                                _ => {}
                            }
                        }
                        None
                    };

                    if let Some((rp, had_ret_type)) = find_colon_rparen_b(bp) {
                        let mut pd2 = 1usize;
                        let mut po = rp;
                        while po > 0 && pd2 > 0 {
                            po -= 1;
                            if roles[po] == ByteRole::LiveCode {
                                if bytes[po] == b')' {
                                    pd2 += 1;
                                } else if bytes[po] == b'(' {
                                    pd2 -= 1;
                                }
                            }
                        }
                        if pd2 != 0 {
                            JsBraceKind::ExprValue
                        } else if let Some(mut before_p) = prev_live_before_b(po) {
                            if roles[before_p] == ByteRole::LiveCode && bytes[before_p] == b'>' {
                                let mut ad = 1usize;
                                let mut aq = before_p;
                                while aq > 0 && ad > 0 {
                                    aq -= 1;
                                    if roles[aq] == ByteRole::LiveCode {
                                        if bytes[aq] == b'>' {
                                            ad += 1;
                                        } else if bytes[aq] == b'<' {
                                            ad -= 1;
                                        }
                                    }
                                }
                                if ad == 0 {
                                    if let Some(bp2) = prev_live_before_b(aq) {
                                        before_p = bp2;
                                    }
                                }
                            }
                            let mut ctrl_hit = false;
                            if !had_ret_type
                                && roles[before_p] == ByteRole::LiveCode
                                && is_ident_byte(bytes[before_p])
                            {
                                let mut ks = before_p;
                                while ks > 0
                                    && roles[ks - 1] == ByteRole::LiveCode
                                    && is_ident_byte(bytes[ks - 1])
                                {
                                    ks -= 1;
                                }
                                if !is_member_dot_b(ks) {
                                    if matches!(
                                        &bytes[ks..=before_p],
                                        b"if" | b"while" | b"for" | b"with" | b"switch" | b"catch"
                                    ) {
                                        ctrl_hit = true;
                                    } else if &bytes[ks..=before_p] == b"await" {
                                        if let Some(fe) = prev_live_before_b(ks) {
                                            if roles[fe] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[fe])
                                            {
                                                let mut fs = fe;
                                                while fs > 0
                                                    && roles[fs - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[fs - 1])
                                                {
                                                    fs -= 1;
                                                }
                                                if !is_member_dot_b(fs) && &bytes[fs..=fe] == b"for"
                                                {
                                                    ctrl_hit = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if ctrl_hit {
                                JsBraceKind::StatementOrDecl
                            } else {
                                let mut cur_opt = Some(before_p);
                                let mut fn_kw_end: Option<usize> = None;
                                if let Some(c1) = cur_opt {
                                    if roles[c1] == ByteRole::LiveCode && is_ident_byte(bytes[c1]) {
                                        let mut ks = c1;
                                        while ks > 0
                                            && roles[ks - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[ks - 1])
                                        {
                                            ks -= 1;
                                        }
                                        if &bytes[ks..=c1] == b"function" {
                                            fn_kw_end = Some(ks);
                                        } else {
                                            cur_opt = prev_live_before_b(ks);
                                        }
                                    }
                                }
                                let mut saw_gen_star = false;
                                if fn_kw_end.is_none() {
                                    if let Some(c2) = cur_opt {
                                        if roles[c2] == ByteRole::LiveCode && bytes[c2] == b'*' {
                                            saw_gen_star = true;
                                            cur_opt = prev_live_before_b(c2);
                                        }
                                    }
                                    if let Some(c3) = cur_opt {
                                        if roles[c3] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[c3])
                                        {
                                            let mut ks2 = c3;
                                            while ks2 > 0
                                                && roles[ks2 - 1] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[ks2 - 1])
                                            {
                                                ks2 -= 1;
                                            }
                                            if &bytes[ks2..=c3] == b"function" {
                                                fn_kw_end = Some(ks2);
                                            }
                                        }
                                    }
                                }
                                if let Some(mut fks) = fn_kw_end {
                                    let mut saw_export = false;
                                    let mut saw_async = false;
                                    for _ in 0..3 {
                                        if let Some(ae) = prev_live_before_b(fks) {
                                            if roles[ae] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[ae])
                                            {
                                                let mut aks = ae;
                                                while aks > 0
                                                    && roles[aks - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[aks - 1])
                                                {
                                                    aks -= 1;
                                                }
                                                let aw = &bytes[aks..=ae];
                                                if aw == b"export" {
                                                    saw_export = true;
                                                    fks = aks;
                                                    break;
                                                } else if aw == b"async" {
                                                    if has_js_line_term_between(bytes, ae, fks) {
                                                        break;
                                                    }
                                                    saw_async = true;
                                                    fks = aks;
                                                } else if aw == b"default" {
                                                    fks = aks;
                                                } else {
                                                    break;
                                                }
                                            } else {
                                                break;
                                            }
                                        } else {
                                            break;
                                        }
                                    }
                                    fn_scope_flags =
                                        Some(JsScopeFlags::FnOrArrow(saw_async, saw_gen_star));
                                    if saw_export
                                        || is_stmt_boundary_at(prev_live_before_b(fks), fks)
                                    {
                                        JsBraceKind::StatementOrDecl
                                    } else {
                                        JsBraceKind::ExprValue
                                    }
                                } else if let Some(ck) = check_class_header_b(bp) {
                                    fn_scope_flags = Some(JsScopeFlags::ClassBody);
                                    ck
                                } else {
                                    // ES2015+ object-literal or class method `[static] [async] [*] [get|set] <prop>(...) [: Ret] {`
                                    // ONLY valid inside an ObjectLiteral (`(ExprValue, None)`) or `ClassBody` at `js_pb_depth == enclosing_pb`;
                                    // in a `StatementOrDecl` / `ArrowBody` container (`main()\n{\n}`), `{` is an ASI block (`[R17-CRIT-I-01]`)!
                                    let (in_obj_lit_b, in_class_body_b) = match enclosing_entry {
                                        Some((_, JsBraceKind::ExprValue, None, epb))
                                            if js_pb_depth == epb =>
                                        {
                                            (true, false)
                                        }
                                        Some((_, _, Some(JsScopeFlags::ClassBody), epb))
                                            if js_pb_depth == epb =>
                                        {
                                            (false, true)
                                        }
                                        _ => (false, false),
                                    };
                                    if !(in_obj_lit_b || in_class_body_b) {
                                        if !had_ret_type
                                            && in_stmt_container
                                            && is_stmt_boundary_at(Some(bp), i)
                                        {
                                            JsBraceKind::StatementOrDecl
                                        } else {
                                            JsBraceKind::ExprValue
                                        }
                                    } else {
                                        let mut m_async = false;
                                        let mut m_gen = false;
                                        let mut prop_start: Option<usize> = None;
                                        let after_prop = if roles[before_p] == ByteRole::LiveCode
                                            && bytes[before_p] == b']'
                                        {
                                            let mut kd = 1usize;
                                            let mut kp = before_p;
                                            while kp > 0 && kd > 0 {
                                                kp -= 1;
                                                if roles[kp] == ByteRole::LiveCode {
                                                    if bytes[kp] == b']' {
                                                        kd += 1;
                                                    } else if bytes[kp] == b'[' {
                                                        kd -= 1;
                                                    }
                                                }
                                            }
                                            if kd == 0 {
                                                prop_start = Some(kp);
                                                prev_live_before_b(kp)
                                            } else {
                                                None
                                            }
                                        } else if roles[before_p] == ByteRole::Literal {
                                            let mut lp = before_p;
                                            while lp > 0 && roles[lp - 1] == ByteRole::Literal {
                                                lp -= 1;
                                            }
                                            prop_start = Some(lp);
                                            prev_live_before_b(lp)
                                        } else if roles[before_p] == ByteRole::LiveCode
                                            && (is_ident_byte(bytes[before_p])
                                                || bytes[before_p].is_ascii_digit()
                                                || bytes[before_p] == b'.')
                                        {
                                            let mut ms = before_p;
                                            while ms > 0 && roles[ms - 1] == ByteRole::LiveCode {
                                                let pb = bytes[ms - 1];
                                                if is_ident_byte(pb) || pb == b'#' || pb == b'.' {
                                                    ms -= 1;
                                                } else if (pb == b'+' || pb == b'-')
                                                    && ms >= 2
                                                    && roles[ms - 2] == ByteRole::LiveCode
                                                    && matches!(bytes[ms - 2], b'e' | b'E')
                                                {
                                                    ms -= 2;
                                                } else {
                                                    break;
                                                }
                                            }
                                            prop_start = Some(ms);
                                            prev_live_before_b(ms)
                                        } else {
                                            None
                                        };
                                        let mut head_s = prop_start.unwrap_or(before_p);
                                        let mut mcur = after_prop;
                                        for _ in 0..4 {
                                            let Some(mc) = mcur else {
                                                break;
                                            };
                                            if roles[mc] == ByteRole::LiveCode && bytes[mc] == b'*'
                                            {
                                                m_gen = true;
                                                head_s = mc;
                                                mcur = prev_live_before_b(mc);
                                                continue;
                                            }
                                            if roles[mc] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[mc])
                                            {
                                                let mut mks = mc;
                                                while mks > 0
                                                    && roles[mks - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[mks - 1])
                                                {
                                                    mks -= 1;
                                                }
                                                let mw = &bytes[mks..=mc];
                                                if mw == b"async" {
                                                    if has_js_line_term_between(bytes, mc, head_s) {
                                                        break;
                                                    }
                                                    m_async = true;
                                                    head_s = mks;
                                                    mcur = prev_live_before_b(mks);
                                                    continue;
                                                }
                                                if matches!(
                                                    mw,
                                                    b"get"
                                                        | b"set"
                                                        | b"static"
                                                        | b"public"
                                                        | b"private"
                                                        | b"protected"
                                                        | b"readonly"
                                                        | b"override"
                                                ) {
                                                    head_s = mks;
                                                    mcur = prev_live_before_b(mks);
                                                    continue;
                                                }
                                            }
                                            break;
                                        }
                                        let valid_meth = prop_start.is_some()
                                            && match mcur {
                                                Some(pe) if roles[pe] == ByteRole::LiveCode => {
                                                    if in_obj_lit_b {
                                                        bytes[pe] == b'{' || bytes[pe] == b','
                                                    } else {
                                                        bytes[pe] == b'{'
                                                            || bytes[pe] == b';'
                                                            || bytes[pe] == b'}'
                                                            || has_js_line_term_between(
                                                                bytes, pe, head_s,
                                                            )
                                                    }
                                                }
                                                Some(pe) if in_class_body_b => {
                                                    has_js_line_term_between(bytes, pe, head_s)
                                                }
                                                _ => false,
                                            };
                                        if valid_meth {
                                            fn_scope_flags =
                                                Some(JsScopeFlags::FnOrArrow(m_async, m_gen));
                                            JsBraceKind::StatementOrDecl
                                        } else if let Some(ck) = check_class_header_b(bp) {
                                            fn_scope_flags = Some(JsScopeFlags::ClassBody);
                                            ck
                                        } else {
                                            JsBraceKind::ExprValue
                                        }
                                    }
                                }
                            }
                        } else if let Some(ck) = check_class_header_b(bp) {
                            fn_scope_flags = Some(JsScopeFlags::ClassBody);
                            ck
                        } else {
                            JsBraceKind::ExprValue
                        }
                    } else if bytes[bp] == b':' {
                        if !in_stmt_container {
                            JsBraceKind::ExprValue
                        } else {
                            // Inside `StatementOrDecl`/`ArrowBody` container: distinguish `case/default/label: {` from ternary `? ... : {`!
                            let mut dp = 0i32;
                            let mut db = 0i32;
                            let mut dk = 0i32;
                            let mut inner_colons = 0i32;
                            let mut saw_qmark = false;
                            let mut saw_case_or_default = false;
                            let mut cur = bp;
                            while cur > 0 {
                                cur -= 1;
                                if roles[cur] != ByteRole::LiveCode {
                                    continue;
                                }
                                let cb = bytes[cur];
                                match cb {
                                    b')' => dp += 1,
                                    b'(' => {
                                        if dp == 0 {
                                            break;
                                        }
                                        dp -= 1;
                                    }
                                    b'}' => db += 1,
                                    b'{' => {
                                        if db == 0 {
                                            break;
                                        }
                                        db -= 1;
                                    }
                                    b']' => dk += 1,
                                    b'[' => {
                                        if dk == 0 {
                                            break;
                                        }
                                        dk -= 1;
                                    }
                                    b';' if dp == 0 && db == 0 && dk == 0 => break,
                                    b':' if dp == 0 && db == 0 && dk == 0 => {
                                        inner_colons += 1;
                                    }
                                    b'?' if dp == 0 && db == 0 && dk == 0 => {
                                        let next_b = if cur + 1 < n { bytes[cur + 1] } else { 0 };
                                        let prev_b = if cur > 0 { bytes[cur - 1] } else { 0 };
                                        let is_opt_chain = next_b == b'.'
                                            && !(cur + 2 < n && bytes[cur + 2].is_ascii_digit());
                                        if !is_opt_chain && next_b != b'?' && prev_b != b'?' {
                                            if inner_colons > 0 {
                                                inner_colons -= 1;
                                            } else {
                                                saw_qmark = true;
                                                break;
                                            }
                                        }
                                    }
                                    _ if dp == 0 && db == 0 && dk == 0 && is_ident_byte(cb) => {
                                        let we = cur;
                                        while cur > 0
                                            && roles[cur - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[cur - 1])
                                        {
                                            cur -= 1;
                                        }
                                        if !is_member_dot_b(cur)
                                            && matches!(&bytes[cur..=we], b"case" | b"default")
                                        {
                                            saw_case_or_default = true;
                                            break;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if saw_case_or_default || !saw_qmark {
                                JsBraceKind::StatementOrDecl
                            } else {
                                JsBraceKind::ExprValue
                            }
                        }
                    } else if let Some(ck) = check_class_header_b(bp) {
                        fn_scope_flags = Some(JsScopeFlags::ClassBody);
                        ck
                    } else if is_ident_byte(bytes[bp]) {
                        let mut wks = bp;
                        while wks > 0
                            && roles[wks - 1] == ByteRole::LiveCode
                            && is_ident_byte(bytes[wks - 1])
                        {
                            wks -= 1;
                        }
                        if !is_member_dot_b(wks)
                            && &bytes[wks..=bp] == b"static"
                            && matches!(
                                enclosing_entry,
                                Some((_, _, Some(JsScopeFlags::ClassBody), epb))
                                    if js_pb_depth == epb
                            )
                        {
                            fn_scope_flags = Some(JsScopeFlags::FnOrArrow(true, false));
                            JsBraceKind::StatementOrDecl
                        } else if (!is_member_dot_b(wks)
                            && (matches!(
                                &bytes[wks..=bp],
                                b"else" | b"do" | b"try" | b"finally" | b"catch" | b"with"
                            ) || (&bytes[wks..=bp] == b"assert"
                                && js_file_is_esm
                                && js_brace_stack.is_empty()
                                && js_pb_depth == 0
                                && prev_live_before_b(wks)
                                    .is_some_and(|p| roles[p] == ByteRole::Literal))))
                            || (in_stmt_container && is_stmt_boundary_at(Some(bp), i))
                        {
                            JsBraceKind::StatementOrDecl
                        } else {
                            JsBraceKind::ExprValue
                        }
                    } else if in_stmt_container && is_stmt_boundary_at(Some(bp), i) {
                        JsBraceKind::StatementOrDecl
                    } else {
                        JsBraceKind::ExprValue
                    }
                }
            };
            js_brace_stack.push((i, brace_kind, fn_scope_flags, js_pb_depth));
            i += 1;
            continue;
        }

        // Track `{`/`}`, `(`/`)`/`[`/`]`, `::`, and `:format` inside an active C# interpolation hole (`brace_depth > 0`):
        // Per ECMA-334 §12.8.3 (`CS8361`), unparenthesized conditional `?:` is forbidden at `brace_depth == 1 && paren_depth == 0`,
        // so EVERY `:` (except `::`) at `brace_depth == 1 && paren_depth == 0` unconditionally starts `:format`!
        if let Some(top) = cs_interp_stack.last_mut() {
            if top.brace_depth > 0 {
                if bytes[i] == b'(' || bytes[i] == b'[' {
                    top.paren_depth += 1;
                    i += 1;
                    continue;
                }
                if bytes[i] == b')' || bytes[i] == b']' {
                    top.paren_depth = top.paren_depth.saturating_sub(1);
                    i += 1;
                    continue;
                }
                if top.brace_depth == 1 && top.paren_depth == 0 {
                    if bytes[i] == b':' && i + 1 < n && bytes[i + 1] == b':' {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == b':' {
                        top.in_format_spec = true;
                        roles[i] = ByteRole::Literal;
                        i += 1;
                        continue;
                    }
                }
                if bytes[i] == b'{' {
                    top.brace_depth += 1;
                    i += 1;
                    continue;
                }
                if bytes[i] == b'}' {
                    if top.brace_depth == 1 {
                        let mut run = 0usize;
                        while i + run < n && bytes[i + run] == b'}' {
                            run += 1;
                        }
                        if run >= top.dollar_cnt {
                            let need = top.dollar_cnt;
                            top.brace_depth = 0;
                            top.paren_depth = 0;
                            for r in &mut roles[i..i + need] {
                                *r = ByteRole::Literal;
                            }
                            i += need;
                            continue;
                        }
                        i += 1;
                        continue;
                    }
                    top.brace_depth -= 1;
                    i += 1;
                    continue;
                }
            }
        }

        // C++20 `pp-number` (`[lex.ppnumber]`): consume digit separators `1'000` / `0xFF'AA` ONLY
        // inside a genuine `pp-number` token, NEVER after identifier prefixes like `u'a'` / `L'a'`!
        if lang == SourceLang::Cpp20
            && (i == 0 || !is_ident_byte(bytes[i - 1]))
            && (bytes[i].is_ascii_digit()
                || (bytes[i] == b'.' && i + 1 < n && bytes[i + 1].is_ascii_digit()))
        {
            while i < n {
                if i + 1 < n
                    && ((matches!(bytes[i], b'e' | b'E' | b'p' | b'P')
                        && matches!(bytes[i + 1], b'+' | b'-'))
                        || (bytes[i] == b'\''
                            && (bytes[i + 1].is_ascii_alphanumeric() || bytes[i + 1] == b'_')))
                {
                    roles[i] = ByteRole::LiveCode;
                    roles[i + 1] = ByteRole::LiveCode;
                    i += 2;
                } else if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.' {
                    roles[i] = ByteRole::LiveCode;
                    i += 1;
                } else {
                    break;
                }
            }
            continue;
        }

        // C++20 raw string literal `[L|u|U|u8]R"delim(...)delim"` (strictly token-bounded AND WG21 P2223R2 Phase-2 `\[ \t\x0B\x0C]*\r?\n` splice-aware!)
        if lang == SourceLang::Cpp20 && bytes[i] == b'R' {
            let skip_cpp_splices = |mut p: usize| -> usize {
                while p + 1 < n && bytes[p] == b'\\' {
                    let mut ws = p + 1;
                    while ws < n && matches!(bytes[ws], b' ' | b'\t' | 0x0B | 0x0C) {
                        ws += 1;
                    }
                    if ws < n && bytes[ws] == b'\n' {
                        p = ws + 1;
                    } else if ws + 1 < n && bytes[ws] == b'\r' && bytes[ws + 1] == b'\n' {
                        p = ws + 2;
                    } else {
                        break;
                    }
                }
                p
            };
            let q_pos = skip_cpp_splices(i + 1);
            if q_pos < n && bytes[q_pos] == b'"' {
                let valid_raw_prefix = if i == 0 || !is_ident_byte(bytes[i - 1]) {
                    true
                } else if matches!(bytes[i - 1], b'L' | b'u' | b'U') {
                    i - 1 == 0 || !is_ident_byte(bytes[i - 2])
                } else if i >= 2 && bytes[i - 2] == b'u' && bytes[i - 1] == b'8' {
                    i - 2 == 0 || !is_ident_byte(bytes[i - 3])
                } else {
                    false
                };
                if valid_raw_prefix {
                    let mut delim: Vec<u8> = Vec::new();
                    let mut d_end = q_pos + 1;
                    while d_end < n {
                        let next_ns = skip_cpp_splices(d_end);
                        if next_ns > d_end {
                            d_end = next_ns;
                            continue;
                        }
                        if bytes[d_end] == b'('
                            || bytes[d_end] == b')'
                            || bytes[d_end] == b'\\'
                            || bytes[d_end].is_ascii_whitespace()
                            || delim.len() > 16
                        {
                            break;
                        }
                        delim.push(bytes[d_end]);
                        d_end += 1;
                    }
                    if d_end < n && bytes[d_end] == b'(' && delim.len() <= 16 {
                        for r in &mut roles[i..=d_end] {
                            *r = ByteRole::Literal;
                        }
                        i = d_end + 1;
                        while i < n {
                            roles[i] = ByteRole::Literal;
                            if bytes[i] == b')' {
                                let mut m = i + 1;
                                let mut di = 0usize;
                                while di < delim.len() {
                                    m = skip_cpp_splices(m);
                                    if m < n && bytes[m] == delim[di] {
                                        m += 1;
                                        di += 1;
                                    } else {
                                        break;
                                    }
                                }
                                if di == delim.len() {
                                    m = skip_cpp_splices(m);
                                    if m < n && bytes[m] == b'"' {
                                        for r in &mut roles[i + 1..=m] {
                                            *r = ByteRole::Literal;
                                        }
                                        i = m + 1;
                                        break;
                                    }
                                }
                            }
                            i += 1;
                        }
                        continue;
                    }
                }
            }
        }

        // C# 13 interpolated strings (`$"..."`, `$@"..."`, `@$"..."`, `$+"""..."""`)
        if lang == SourceLang::CSharp13 && (bytes[i] == b'$' || bytes[i] == b'@') {
            let start_tok = i;
            let mut j = i;
            let mut dollar_cnt = 0usize;
            let mut has_at = false;
            while j < n && (bytes[j] == b'$' || bytes[j] == b'@') {
                if bytes[j] == b'$' {
                    dollar_cnt += 1;
                } else {
                    has_at = true;
                }
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                let mut q_count = 0usize;
                while j + q_count < n && bytes[j + q_count] == b'"' {
                    q_count += 1;
                }
                if q_count >= 3 && !has_at {
                    for r in &mut roles[start_tok..j + q_count] {
                        *r = ByteRole::Literal;
                    }
                    i = j + q_count;
                    if dollar_cnt > 0 {
                        cs_interp_stack.push(CsInterpFrame {
                            is_verbatim: false,
                            raw_quotes: q_count,
                            dollar_cnt,
                            brace_depth: 0,
                            paren_depth: 0,
                            in_format_spec: false,
                        });
                    } else {
                        while i < n {
                            if bytes[i] == b'"' {
                                let mut run = 0usize;
                                while i + run < n && bytes[i + run] == b'"' {
                                    roles[i + run] = ByteRole::Literal;
                                    run += 1;
                                }
                                i += run;
                                if run >= q_count {
                                    break;
                                }
                                continue;
                            }
                            roles[i] = ByteRole::Literal;
                            i += 1;
                        }
                    }
                    continue;
                } else if dollar_cnt <= 1 {
                    // `@"..."`, `$"..."`, `$@"..."`, `@$"..."`
                    // Note: for `@""` / `$@""` empty verbatim string, `q_count == 2` is open+close!
                    if dollar_cnt == 0 && has_at {
                        roles[start_tok] = ByteRole::Literal;
                        roles[j] = ByteRole::Literal;
                        i = j + 1;
                        while i < n {
                            roles[i] = ByteRole::Literal;
                            if bytes[i] == b'"' {
                                if i + 1 < n && bytes[i + 1] == b'"' {
                                    roles[i + 1] = ByteRole::Literal;
                                    i += 2;
                                    continue;
                                }
                                i += 1;
                                break;
                            }
                            i += 1;
                        }
                        continue;
                    } else if dollar_cnt == 1 {
                        for r in &mut roles[start_tok..=j] {
                            *r = ByteRole::Literal;
                        }
                        i = j + 1;
                        cs_interp_stack.push(CsInterpFrame {
                            is_verbatim: has_at,
                            raw_quotes: 0,
                            dollar_cnt: 1,
                            brace_depth: 0,
                            paren_depth: 0,
                            in_format_spec: false,
                        });
                        continue;
                    }
                }
            }
        }

        // C# 11+ non-interpolated raw string literal `"""..."""`
        if lang == SourceLang::CSharp13
            && i + 2 < n
            && bytes[i] == b'"'
            && bytes[i + 1] == b'"'
            && bytes[i + 2] == b'"'
        {
            let mut q_count = 0usize;
            while i + q_count < n && bytes[i + q_count] == b'"' {
                roles[i + q_count] = ByteRole::Literal;
                q_count += 1;
            }
            i += q_count;
            while i < n {
                if bytes[i] == b'"' {
                    let mut run = 0usize;
                    while i + run < n && bytes[i + run] == b'"' {
                        roles[i + run] = ByteRole::Literal;
                        run += 1;
                    }
                    i += run;
                    if run >= q_count {
                        break;
                    }
                    continue;
                }
                roles[i] = ByteRole::Literal;
                i += 1;
            }
            continue;
        }

        // ECMAScript template literal `` `...` `` & RegExp literal `/pattern/flags` (`SourceLang::Js`)
        if lang == SourceLang::Js && bytes[i] == b'`' {
            roles[i] = ByteRole::Literal;
            js_tmpl_open_stack.push(i);
            js_tmpl_brace_stack.push(0);
            i += 1;
            continue;
        }
        if lang == SourceLang::Js && bytes[i] == b'/' {
            let prev_live_pos_before = |start_idx: usize| -> Option<usize> {
                let mut cur = start_idx;
                while cur > 0 {
                    cur -= 1;
                    if roles[cur] == ByteRole::Comment
                        || (roles[cur] == ByteRole::LiveCode && bytes[cur].is_ascii_whitespace())
                    {
                        continue;
                    }
                    return Some(cur);
                }
                None
            };
            let is_member_dot_before = |ident_start: usize| -> bool {
                if let Some(d) = prev_live_pos_before(ident_start) {
                    if roles[d] == ByteRole::LiveCode && bytes[d] == b'.' {
                        let is_spread = d >= 2
                            && roles[d - 1] == ByteRole::LiveCode
                            && bytes[d - 1] == b'.'
                            && roles[d - 2] == ByteRole::LiveCode
                            && bytes[d - 2] == b'.';
                        return !is_spread;
                    }
                }
                false
            };
            let is_inside_for_header = |pos_idx: usize,
                                        resolve_ay: &dyn Fn(usize) -> (bool, bool)|
             -> bool {
                // `[R29-A-CRIT-04]` & `[R30-B-CRIT-03]`: `of` is contextual keyword in `for ([await] LHS_or_Decl of Expr)` ONLY BEFORE
                // any `;` or `=` at depth `(0, 0, 0)` AND ONLY when preceded by a binding/LHS end token (`ident`, `]`, `}`, `)`).
                let Some(prev_tok) = prev_live_pos_before(pos_idx) else {
                    return false;
                };
                if roles[prev_tok] != ByteRole::LiveCode {
                    return false;
                }
                let ptb = bytes[prev_tok];
                if !(is_ident_byte(ptb) || matches!(ptb, b']' | b'}' | b')')) {
                    return false;
                }
                if is_ident_byte(ptb) {
                    let mut pws = prev_tok;
                    while pws > 0
                        && roles[pws - 1] == ByteRole::LiveCode
                        && is_ident_byte(bytes[pws - 1])
                    {
                        pws -= 1;
                    }
                    if !is_member_dot_before(pws) {
                        let pw = &bytes[pws..=prev_tok];
                        if matches!(
                            pw,
                            b"let"
                                | b"const"
                                | b"var"
                                | b"in"
                                | b"instanceof"
                                | b"typeof"
                                | b"void"
                                | b"delete"
                                | b"new"
                                | b"return"
                                | b"throw"
                        ) {
                            return false;
                        }
                        if pw == b"of" {
                            // `[R32-B-CRIT-03]` Part A & `[R33-A-CRIT-04]` #1: Allow BOTH
                            // `for (const/let/var of of ...)` AND pre-declared `for (of of ...)`!
                            let bound_by_decl_or_for_paren =
                                prev_live_pos_before(pws).is_some_and(|de| {
                                    roles[de] == ByteRole::LiveCode
                                        && (bytes[de] == b'('
                                            || (is_ident_byte(bytes[de]) && {
                                                let mut ds = de;
                                                while ds > 0
                                                    && roles[ds - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[ds - 1])
                                                {
                                                    ds -= 1;
                                                }
                                                !is_member_dot_before(ds)
                                                    && matches!(
                                                        &bytes[ds..=de],
                                                        b"let" | b"const" | b"var"
                                                    )
                                            }))
                                });
                            if !bound_by_decl_or_for_paren {
                                return false;
                            }
                        }
                        if pw == b"await" && resolve_ay(pws).0 {
                            return false;
                        }
                        if pw == b"yield" && resolve_ay(pws).1 {
                            return false;
                        }
                    }
                }
                let mut pd = 0i32;
                let mut bd = 0i32;
                let mut kd = 0i32;
                let mut cur = pos_idx;
                while cur > 0 {
                    cur -= 1;
                    if roles[cur] != ByteRole::LiveCode {
                        continue;
                    }
                    match bytes[cur] {
                        b';' | b'=' if pd == 0 && bd == 0 && kd == 0 => {
                            return false;
                        }
                        b']' => kd += 1,
                        b'[' => {
                            if kd == 0 {
                                return false;
                            }
                            kd -= 1;
                        }
                        b')' => pd += 1,
                        b'(' => {
                            if pd == 0 && bd == 0 && kd == 0 {
                                if let Some(ke) = prev_live_pos_before(cur) {
                                    if roles[ke] == ByteRole::LiveCode && is_ident_byte(bytes[ke]) {
                                        let mut ks = ke;
                                        while ks > 0
                                            && roles[ks - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[ks - 1])
                                        {
                                            ks -= 1;
                                        }
                                        if !is_member_dot_before(ks) {
                                            if &bytes[ks..=ke] == b"for" {
                                                return true;
                                            }
                                            if &bytes[ks..=ke] == b"await" {
                                                if let Some(fe) = prev_live_pos_before(ks) {
                                                    if roles[fe] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[fe])
                                                    {
                                                        let mut fs = fe;
                                                        while fs > 0
                                                            && roles[fs - 1] == ByteRole::LiveCode
                                                            && is_ident_byte(bytes[fs - 1])
                                                        {
                                                            fs -= 1;
                                                        }
                                                        return !is_member_dot_before(fs)
                                                            && &bytes[fs..=fe] == b"for";
                                                    }
                                                }
                                            }
                                        }
                                        return false;
                                    }
                                }
                                return false;
                            }
                            pd -= 1;
                        }
                        b'}' => bd += 1,
                        b'{' => {
                            if bd == 0 {
                                return false;
                            }
                            bd -= 1;
                        }
                        _ => {}
                    }
                }
                false
            };

            let resolve_ay_at = |ks: usize| -> (bool, bool) {
                // Per ECMA-262 §12.1.1 & §15, `[Await]` and `[Yield]` are lexical grammar parameters
                // determined strictly by the innermost enclosing function, method, concise arrow,
                // or formal parameter list (where `await`/`yield` CANNOT be bound as an identifier
                // when `[+Await]`/`[+Yield]` holds, and is NEVER a unary keyword when `[~Await]`/`[~Yield]` holds)!
                let obj_cls_at = |target_pos: usize| -> (bool, bool) {
                    match js_brace_stack
                        .iter()
                        .rev()
                        .find(|(bp0, _, _, _)| *bp0 < target_pos)
                        .copied()
                    {
                        Some((_, JsBraceKind::ExprValue, None, _)) => (true, false),
                        Some((_, _, Some(JsScopeFlags::ClassBody), _)) => (false, true),
                        _ => (false, false),
                    }
                };
                let base_encl_ay = {
                    let b_ay = js_brace_stack
                        .iter()
                        .rev()
                        .find_map(|(bp0, _, fl, _)| match *fl {
                            Some(JsScopeFlags::FnOrArrow(ia, ig)) => Some((*bp0, (ia, ig))),
                            Some(JsScopeFlags::ClassBody) => Some((*bp0, (false, false))),
                            None => None,
                        });
                    let c_ay = js_concise_arrow_stack
                        .last()
                        .map(|f| (f.arrow_pos, (f.is_async, false)));
                    match (b_ay, c_ay) {
                        (Some((bp0, b0)), Some((ap0, c0))) => {
                            if ap0 > bp0 {
                                c0
                            } else {
                                b0
                            }
                        }
                        (Some((_, b0)), None) => b0,
                        (None, Some((_, c0))) => c0,
                        (None, None) => (js_file_is_esm, false),
                    }
                };
                let param_list_fn = {
                    // Check if `ks` sits inside an unclosed formal parameter list `(...) =>` or `function[*]/method(...) {`!
                    let mut pscan = ks;
                    let mut dp = 0i32;
                    let mut db = 0i32;
                    let mut dk = 0i32;
                    let mut found_param_scope: Option<(usize, (bool, bool))> = None;
                    while pscan > 0 {
                        pscan -= 1;
                        if roles[pscan] != ByteRole::LiveCode {
                            continue;
                        }
                        match bytes[pscan] {
                            b')' => dp += 1,
                            b'(' => {
                                if dp > 0 {
                                    dp -= 1;
                                } else if db == 0 && dk == 0 {
                                    let tern_cnt =
                                        count_unmatched_ternary_qmarks_before(&roles, pscan);
                                    let obj_cls_encl = obj_cls_at(pscan);
                                    let (follow, _) = classify_rparen_follow(
                                        &roles,
                                        pscan,
                                        tern_cnt,
                                        obj_cls_encl,
                                        base_encl_ay,
                                    );
                                    match follow {
                                        RparenFollow::Other => {}
                                        RparenFollow::Arrow => {
                                            let mut a_async = false;
                                            if let Some(pe) = prev_live_pos_before(pscan) {
                                                if roles[pe] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[pe])
                                                {
                                                    let mut ps = pe;
                                                    while ps > 0
                                                        && roles[ps - 1] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[ps - 1])
                                                    {
                                                        ps -= 1;
                                                    }
                                                    if !is_member_dot_before(ps)
                                                        && &bytes[ps..=pe] == b"async"
                                                        && !has_js_line_term_between(
                                                            bytes, pe, pscan,
                                                        )
                                                    {
                                                        a_async = true;
                                                    }
                                                }
                                            }
                                            found_param_scope = Some((pscan, (a_async, false)));
                                            break;
                                        }
                                        RparenFollow::Brace => {
                                            // Skip optional `<TypeParams>` before `(`
                                            let mut before_p_opt = prev_live_pos_before(pscan);
                                            if let Some(bp1) = before_p_opt {
                                                if roles[bp1] == ByteRole::LiveCode
                                                    && bytes[bp1] == b'>'
                                                {
                                                    let mut ad = 1usize;
                                                    let mut aq = bp1;
                                                    while aq > 0 && ad > 0 {
                                                        aq -= 1;
                                                        if roles[aq] == ByteRole::LiveCode {
                                                            if bytes[aq] == b'>' {
                                                                ad += 1;
                                                            } else if bytes[aq] == b'<' {
                                                                ad -= 1;
                                                            }
                                                        }
                                                    }
                                                    if ad == 0 {
                                                        before_p_opt = prev_live_pos_before(aq);
                                                    }
                                                }
                                            }
                                            if let Some(bp1) = before_p_opt {
                                                let mut is_ctrl = false;
                                                if roles[bp1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[bp1])
                                                {
                                                    let mut ks1 = bp1;
                                                    while ks1 > 0
                                                        && roles[ks1 - 1] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[ks1 - 1])
                                                    {
                                                        ks1 -= 1;
                                                    }
                                                    if !is_member_dot_before(ks1) {
                                                        let w1 = &bytes[ks1..=bp1];
                                                        if matches!(
                                                            w1,
                                                            b"if"
                                                                | b"while"
                                                                | b"for"
                                                                | b"with"
                                                                | b"switch"
                                                                | b"catch"
                                                        ) {
                                                            is_ctrl = true;
                                                        } else if w1 == b"await" {
                                                            if let Some(fe) =
                                                                prev_live_pos_before(ks1)
                                                            {
                                                                if roles[fe] == ByteRole::LiveCode
                                                                    && is_ident_byte(bytes[fe])
                                                                {
                                                                    let mut fs = fe;
                                                                    while fs > 0
                                                                        && roles[fs - 1]
                                                                            == ByteRole::LiveCode
                                                                        && is_ident_byte(
                                                                            bytes[fs - 1],
                                                                        )
                                                                    {
                                                                        fs -= 1;
                                                                    }
                                                                    if !is_member_dot_before(fs)
                                                                        && &bytes[fs..=fe] == b"for"
                                                                    {
                                                                        is_ctrl = true;
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                if !is_ctrl {
                                                    // Check `function [*]` (including anonymous `function*(...)`!) or ES2015+ method!
                                                    let mut c_opt = Some(bp1);
                                                    let mut fn_kw: Option<usize> = None;
                                                    let mut gen_star = false;
                                                    if let Some(c1) = c_opt {
                                                        if roles[c1] == ByteRole::LiveCode
                                                            && is_ident_byte(bytes[c1])
                                                        {
                                                            let mut ks1 = c1;
                                                            while ks1 > 0
                                                                && roles[ks1 - 1]
                                                                    == ByteRole::LiveCode
                                                                && is_ident_byte(bytes[ks1 - 1])
                                                            {
                                                                ks1 -= 1;
                                                            }
                                                            if &bytes[ks1..=c1] == b"function" {
                                                                fn_kw = Some(ks1);
                                                            } else {
                                                                c_opt = prev_live_pos_before(ks1);
                                                            }
                                                        }
                                                    }
                                                    if fn_kw.is_none() {
                                                        if let Some(c2) = c_opt {
                                                            if roles[c2] == ByteRole::LiveCode
                                                                && bytes[c2] == b'*'
                                                            {
                                                                gen_star = true;
                                                                c_opt = prev_live_pos_before(c2);
                                                            }
                                                        }
                                                        if let Some(c3) = c_opt {
                                                            if roles[c3] == ByteRole::LiveCode
                                                                && is_ident_byte(bytes[c3])
                                                            {
                                                                let mut ks3 = c3;
                                                                while ks3 > 0
                                                                    && roles[ks3 - 1]
                                                                        == ByteRole::LiveCode
                                                                    && is_ident_byte(bytes[ks3 - 1])
                                                                {
                                                                    ks3 -= 1;
                                                                }
                                                                if &bytes[ks3..=c3] == b"function" {
                                                                    fn_kw = Some(ks3);
                                                                }
                                                            }
                                                        }
                                                    }
                                                    if let Some(fks) = fn_kw {
                                                        let mut f_async = false;
                                                        if let Some(ae) = prev_live_pos_before(fks)
                                                        {
                                                            if roles[ae] == ByteRole::LiveCode
                                                                && is_ident_byte(bytes[ae])
                                                            {
                                                                let mut aks = ae;
                                                                while aks > 0
                                                                    && roles[aks - 1]
                                                                        == ByteRole::LiveCode
                                                                    && is_ident_byte(bytes[aks - 1])
                                                                {
                                                                    aks -= 1;
                                                                }
                                                                if &bytes[aks..=ae] == b"async"
                                                                    && !has_js_line_term_between(
                                                                        bytes, ae, fks,
                                                                    )
                                                                {
                                                                    f_async = true;
                                                                }
                                                            }
                                                        }
                                                        found_param_scope =
                                                            Some((pscan, (f_async, gen_star)));
                                                        break;
                                                    } else if obj_cls_encl.0 || obj_cls_encl.1 {
                                                        // ES2015+ method formal parameter list `[static] [async] [*] <prop>(...)`
                                                        // ONLY inside an ObjectLiteral or `ClassBody` with valid boundary (`[R17-CRIT-I-02]`)!
                                                        let mut m_async = false;
                                                        let mut m_gen = false;
                                                        let mut prop_start: Option<usize> = None;
                                                        let after_prop = if roles[bp1]
                                                            == ByteRole::LiveCode
                                                            && bytes[bp1] == b']'
                                                        {
                                                            let mut kd2 = 1usize;
                                                            let mut kp = bp1;
                                                            while kp > 0 && kd2 > 0 {
                                                                kp -= 1;
                                                                if roles[kp] == ByteRole::LiveCode {
                                                                    if bytes[kp] == b']' {
                                                                        kd2 += 1;
                                                                    } else if bytes[kp] == b'[' {
                                                                        kd2 -= 1;
                                                                    }
                                                                }
                                                            }
                                                            if kd2 == 0 {
                                                                prop_start = Some(kp);
                                                                prev_live_pos_before(kp)
                                                            } else {
                                                                None
                                                            }
                                                        } else if roles[bp1] == ByteRole::Literal {
                                                            let mut lp = bp1;
                                                            while lp > 0
                                                                && roles[lp - 1]
                                                                    == ByteRole::Literal
                                                            {
                                                                lp -= 1;
                                                            }
                                                            prop_start = Some(lp);
                                                            prev_live_pos_before(lp)
                                                        } else if roles[bp1] == ByteRole::LiveCode
                                                            && (is_ident_byte(bytes[bp1])
                                                                || bytes[bp1].is_ascii_digit()
                                                                || bytes[bp1] == b'.')
                                                        {
                                                            let mut ms = bp1;
                                                            while ms > 0
                                                                && roles[ms - 1]
                                                                    == ByteRole::LiveCode
                                                            {
                                                                let pb = bytes[ms - 1];
                                                                if is_ident_byte(pb)
                                                                    || pb == b'#'
                                                                    || pb == b'.'
                                                                {
                                                                    ms -= 1;
                                                                } else if (pb == b'+' || pb == b'-')
                                                                    && ms >= 2
                                                                    && roles[ms - 2]
                                                                        == ByteRole::LiveCode
                                                                    && matches!(
                                                                        bytes[ms - 2],
                                                                        b'e' | b'E'
                                                                    )
                                                                {
                                                                    ms -= 2;
                                                                } else {
                                                                    break;
                                                                }
                                                            }
                                                            prop_start = Some(ms);
                                                            prev_live_pos_before(ms)
                                                        } else {
                                                            None
                                                        };
                                                        let mut head_s = prop_start.unwrap_or(bp1);
                                                        let mut mcur = after_prop;
                                                        for _ in 0..4 {
                                                            let Some(mc) = mcur else {
                                                                break;
                                                            };
                                                            if roles[mc] == ByteRole::LiveCode
                                                                && bytes[mc] == b'*'
                                                            {
                                                                m_gen = true;
                                                                head_s = mc;
                                                                mcur = prev_live_pos_before(mc);
                                                                continue;
                                                            }
                                                            if roles[mc] == ByteRole::LiveCode
                                                                && is_ident_byte(bytes[mc])
                                                            {
                                                                let mut mks = mc;
                                                                while mks > 0
                                                                    && roles[mks - 1]
                                                                        == ByteRole::LiveCode
                                                                    && is_ident_byte(bytes[mks - 1])
                                                                {
                                                                    mks -= 1;
                                                                }
                                                                let mw = &bytes[mks..=mc];
                                                                if mw == b"async" {
                                                                    if has_js_line_term_between(
                                                                        bytes, mc, head_s,
                                                                    ) {
                                                                        break;
                                                                    }
                                                                    m_async = true;
                                                                    head_s = mks;
                                                                    mcur =
                                                                        prev_live_pos_before(mks);
                                                                    continue;
                                                                }
                                                                if matches!(
                                                                    mw,
                                                                    b"get"
                                                                        | b"set"
                                                                        | b"static"
                                                                        | b"public"
                                                                        | b"private"
                                                                        | b"protected"
                                                                        | b"readonly"
                                                                        | b"override"
                                                                ) {
                                                                    head_s = mks;
                                                                    mcur =
                                                                        prev_live_pos_before(mks);
                                                                    continue;
                                                                }
                                                            }
                                                            break;
                                                        }
                                                        let valid_meth = prop_start.is_some()
                                                            && match mcur {
                                                                Some(pe)
                                                                    if roles[pe]
                                                                        == ByteRole::LiveCode =>
                                                                {
                                                                    if obj_cls_encl.0 {
                                                                        bytes[pe] == b'{'
                                                                            || bytes[pe] == b','
                                                                    } else {
                                                                        bytes[pe]
                                                                                        == b'{'
                                                                                        || bytes[pe]
                                                                                            == b';'
                                                                                        || bytes[pe]
                                                                                            == b'}'
                                                                                        || has_js_line_term_between(bytes, pe, head_s)
                                                                    }
                                                                }
                                                                Some(pe) if obj_cls_encl.1 => {
                                                                    has_js_line_term_between(
                                                                        bytes, pe, head_s,
                                                                    )
                                                                }
                                                                _ => false,
                                                            };
                                                        if valid_meth {
                                                            found_param_scope =
                                                                Some((pscan, (m_async, m_gen)));
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            b'}' => db += 1,
                            b'{' => {
                                if db > 0 {
                                    db -= 1;
                                } else {
                                    break;
                                }
                            }
                            b']' => dk += 1,
                            b'[' if dk > 0 => {
                                dk -= 1;
                            }
                            _ => {}
                        }
                    }
                    found_param_scope
                };
                let brace_fn = js_brace_stack.iter().rev().find_map(|(bpos, _, fl, _)| {
                    match *fl {
                        Some(JsScopeFlags::FnOrArrow(ia, ig)) => Some((*bpos, (ia, ig))),
                        Some(JsScopeFlags::ClassBody) => {
                            // ES2022 class field initializer `= ...` resets `[~Await, ~Yield]`,
                            // including ASI termination before a subsequent class element (`x = 1\n static [...]`),
                            // while computed property keys `[expr]` inherit the outer scope!
                            let mut eq_seen = false;
                            let mut saw_rhs_tok = false;
                            let mut prev_can_end_expr = false;
                            let mut saw_newline_since_tok = false;
                            let mut brace_opened_in_eq = false;
                            let mut pending_arrow_at_top = false;
                            let mut brace_was_arrow_body = false;
                            let mut m_ternary_qmarks = 0usize;
                            let mut m_dp = 0i32;
                            let mut m_db = 0i32;
                            let mut m_dk = 0i32;
                            let mut idx = *bpos + 1;
                            while idx < ks {
                                if m_dp == 0
                                    && m_db == 0
                                    && m_dk == 0
                                    && (bytes[idx] == b'\n'
                                        || bytes[idx] == b'\r'
                                        || (idx + 2 < n
                                            && bytes[idx] == 0xE2
                                            && bytes[idx + 1] == 0x80
                                            && (bytes[idx + 2] == 0xA8 || bytes[idx + 2] == 0xA9)))
                                {
                                    saw_newline_since_tok = true;
                                }
                                if roles[idx] == ByteRole::Literal {
                                    if m_dp == 0 && m_db == 0 && m_dk == 0 {
                                        if eq_seen
                                            && saw_rhs_tok
                                            && saw_newline_since_tok
                                            && prev_can_end_expr
                                            && (bytes[idx] == b'"' || bytes[idx] == b'\'')
                                        {
                                            // String-named class method/field `"m"()` after un-semicoloned field init!
                                            eq_seen = false;
                                            saw_rhs_tok = false;
                                            prev_can_end_expr = false;
                                            saw_newline_since_tok = false;
                                        } else if eq_seen {
                                            saw_rhs_tok = true;
                                            prev_can_end_expr = true;
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    idx += 1;
                                    continue;
                                }
                                if roles[idx] != ByteRole::LiveCode
                                    || bytes[idx].is_ascii_whitespace()
                                {
                                    idx += 1;
                                    continue;
                                }
                                let cb = bytes[idx];
                                if m_dp == 0
                                    && m_db == 0
                                    && m_dk == 0
                                    && eq_seen
                                    && saw_rhs_tok
                                    && saw_newline_since_tok
                                    && prev_can_end_expr
                                {
                                    if cb == b'#'
                                        || cb.is_ascii_digit()
                                        || (cb == b'.'
                                            && idx + 1 < n
                                            && bytes[idx + 1].is_ascii_digit())
                                    {
                                        eq_seen = false;
                                    } else if is_ident_byte(cb) {
                                        let mut iend = idx + 1;
                                        while iend < ks
                                            && roles[iend] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[iend])
                                        {
                                            iend += 1;
                                        }
                                        let w = &bytes[idx..iend];
                                        if w != b"in" && w != b"instanceof" && w != b"extends" {
                                            eq_seen = false;
                                        }
                                    }
                                }
                                if m_dp == 0 && m_db == 0 && m_dk == 0 && cb != b'{' {
                                    pending_arrow_at_top = false;
                                }
                                match cb {
                                    b'(' => {
                                        m_dp += 1;
                                        if m_dp == 1 && m_db == 0 && m_dk == 0 {
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b')' => {
                                        m_dp = (m_dp - 1).max(0);
                                        if m_dp == 0 && m_db == 0 && m_dk == 0 && eq_seen {
                                            saw_rhs_tok = true;
                                            prev_can_end_expr = true;
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b'{' => {
                                        if m_dp == 0 && m_db == 0 && m_dk == 0 {
                                            brace_opened_in_eq = eq_seen;
                                            brace_was_arrow_body = pending_arrow_at_top;
                                            pending_arrow_at_top = false;
                                            saw_newline_since_tok = false;
                                        }
                                        m_db += 1;
                                    }
                                    b'}' => {
                                        m_db = (m_db - 1).max(0);
                                        if m_dp == 0 && m_db == 0 && m_dk == 0 {
                                            if brace_opened_in_eq && eq_seen {
                                                if brace_was_arrow_body && m_ternary_qmarks == 0 {
                                                    eq_seen = false;
                                                    saw_rhs_tok = false;
                                                    prev_can_end_expr = false;
                                                } else {
                                                    saw_rhs_tok = true;
                                                    prev_can_end_expr = true;
                                                }
                                            } else {
                                                eq_seen = false;
                                            }
                                            brace_was_arrow_body = false;
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b'[' => {
                                        m_dk += 1;
                                        if m_dp == 0 && m_db == 0 && m_dk == 1 {
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b']' => {
                                        m_dk = (m_dk - 1).max(0);
                                        if m_dp == 0 && m_db == 0 && m_dk == 0 && eq_seen {
                                            saw_rhs_tok = true;
                                            prev_can_end_expr = true;
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b';' if m_dp == 0 && m_db == 0 && m_dk == 0 => {
                                        eq_seen = false;
                                        saw_rhs_tok = false;
                                        prev_can_end_expr = false;
                                        saw_newline_since_tok = false;
                                        m_ternary_qmarks = 0;
                                    }
                                    b'?' if m_dp == 0 && m_db == 0 && m_dk == 0 => {
                                        let prev_c = if idx > 0 { bytes[idx - 1] } else { 0 };
                                        let next_c = if idx + 1 < n { bytes[idx + 1] } else { 0 };
                                        let is_opt_c = next_c == b'.'
                                            && !(idx + 2 < n && bytes[idx + 2].is_ascii_digit());
                                        if eq_seen && prev_c != b'?' && next_c != b'?' && !is_opt_c
                                        {
                                            m_ternary_qmarks += 1;
                                            prev_can_end_expr = false;
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b':' if m_dp == 0 && m_db == 0 && m_dk == 0 => {
                                        if eq_seen {
                                            m_ternary_qmarks = m_ternary_qmarks.saturating_sub(1);
                                            prev_can_end_expr = false;
                                            saw_newline_since_tok = false;
                                        }
                                    }
                                    b'=' if m_dp == 0 && m_db == 0 && m_dk == 0 => {
                                        let prev_c = if idx > 0 { bytes[idx - 1] } else { 0 };
                                        let next_c = if idx + 1 < n { bytes[idx + 1] } else { 0 };
                                        if next_c == b'>' {
                                            if eq_seen {
                                                pending_arrow_at_top = true;
                                                prev_can_end_expr = false;
                                                saw_newline_since_tok = false;
                                            }
                                            idx += 2;
                                            continue;
                                        }
                                        if !matches!(prev_c, b'=' | b'!' | b'<' | b'>')
                                            && next_c != b'='
                                        {
                                            eq_seen = true;
                                            saw_rhs_tok = false;
                                            prev_can_end_expr = false;
                                            m_ternary_qmarks = 0;
                                        } else if eq_seen {
                                            prev_can_end_expr = false;
                                        }
                                        saw_newline_since_tok = false;
                                    }
                                    _ if m_dp == 0 && m_db == 0 && m_dk == 0 => {
                                        if is_ident_byte(cb) {
                                            let mut iend = idx + 1;
                                            while iend < ks
                                                && roles[iend] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[iend])
                                            {
                                                iend += 1;
                                            }
                                            let w = &bytes[idx..iend];
                                            if eq_seen {
                                                saw_rhs_tok = true;
                                                prev_can_end_expr = !matches!(
                                                    w,
                                                    b"typeof"
                                                        | b"void"
                                                        | b"delete"
                                                        | b"new"
                                                        | b"in"
                                                        | b"instanceof"
                                                        | b"class"
                                                        | b"extends"
                                                        | b"function"
                                                );
                                            }
                                            saw_newline_since_tok = false;
                                            idx = iend;
                                            continue;
                                        }
                                        if eq_seen {
                                            if cb.is_ascii_digit()
                                                || (cb == b'.'
                                                    && idx > 0
                                                    && roles[idx - 1] == ByteRole::LiveCode
                                                    && bytes[idx - 1].is_ascii_digit())
                                            {
                                                saw_rhs_tok = true;
                                                prev_can_end_expr = true;
                                                saw_newline_since_tok = false;
                                                idx += 1;
                                                continue;
                                            }
                                            if (cb == b'+' || cb == b'-')
                                                && idx + 1 < ks
                                                && roles[idx + 1] == ByteRole::LiveCode
                                                && bytes[idx + 1] == cb
                                            {
                                                if prev_can_end_expr {
                                                    prev_can_end_expr = true;
                                                }
                                                saw_newline_since_tok = false;
                                                idx += 2;
                                                continue;
                                            }
                                            prev_can_end_expr = false;
                                        }
                                        saw_newline_since_tok = false;
                                    }
                                    _ => {}
                                }
                                idx += 1;
                            }
                            if eq_seen {
                                Some((*bpos, (false, false)))
                            } else {
                                None
                            }
                        }
                        None => None,
                    }
                });
                let concise_fn = js_concise_arrow_stack
                    .last()
                    .map(|f| (f.arrow_pos, (f.is_async, false)));
                let mut encl_fn = match (brace_fn, concise_fn) {
                    (Some((bp0, bpair)), Some((ap0, cpair))) => {
                        if ap0 > bp0 {
                            Some((ap0, cpair))
                        } else {
                            Some((bp0, bpair))
                        }
                    }
                    (Some(bf), None) => Some(bf),
                    (None, Some(cf)) => Some(cf),
                    (None, None) => None,
                };
                if let Some((ppos, ppair)) = param_list_fn {
                    if encl_fn.is_none_or(|(epos, _)| ppos > epos) {
                        encl_fn = Some((ppos, ppair));
                    }
                }
                match encl_fn {
                    Some((_, (is_async_f, is_gen_f))) => (is_async_f, is_gen_f),
                    None => (js_file_is_esm, false),
                }
            };

            let prev_pos = prev_live_pos_before(i);
            let is_js_regex = match prev_pos {
                None => true,
                Some(p) if js_tmpl_hole_open_braces.contains(&p) => true,
                Some(p) if roles[p] != ByteRole::LiveCode => {
                    // `[R29-A-CRIT-05]`: Across a line terminator at top level, `/` after an ESM module specifier
                    // (`import "..."\n/re/`, `import/export ... from "..."\n/re/`) or TypeScript literal type alias
                    // (`type Mode = "fast"\n/re/`) follows ASI and begins a RegExp literal!
                    if roles[p] == ByteRole::Literal
                        && has_js_line_term_between(bytes, p, i)
                        && js_brace_stack.is_empty()
                        && js_pb_depth == 0
                        && js_tmpl_brace_stack.is_empty()
                    {
                        let mut ls = p;
                        while ls > 0 && roles[ls - 1] == ByteRole::Literal {
                            ls -= 1;
                        }
                        let mut is_decl_lit_asi = false;
                        let is_quoted_str = matches!(bytes[ls], b'"' | b'\'');
                        if let Some(pe) = prev_live_pos_before(ls) {
                            if is_quoted_str
                                && roles[pe] == ByteRole::LiveCode
                                && is_ident_byte(bytes[pe])
                            {
                                let mut ps = pe;
                                while ps > 0
                                    && roles[ps - 1] == ByteRole::LiveCode
                                    && is_ident_byte(bytes[ps - 1])
                                {
                                    ps -= 1;
                                }
                                let pw = &bytes[ps..=pe];
                                if !is_member_dot_before(ps) {
                                    if pw == b"import" {
                                        is_decl_lit_asi = js_file_is_esm;
                                    } else if pw == b"from" && js_file_is_esm {
                                        // Verify statement starts with top-level `import` or `export`!
                                        let mut cur_f = ps;
                                        let mut db_f = 0i32;
                                        while cur_f > 0 {
                                            cur_f -= 1;
                                            if roles[cur_f] != ByteRole::LiveCode {
                                                continue;
                                            }
                                            match bytes[cur_f] {
                                                b'}' => {
                                                    if db_f == 0 {
                                                        // `{ ... } from "..."`: open `{` of named import/export!
                                                        db_f += 1;
                                                    } else {
                                                        db_f += 1;
                                                    }
                                                }
                                                b'{' => {
                                                    if db_f == 0 {
                                                        break;
                                                    }
                                                    db_f -= 1;
                                                }
                                                b';' if db_f == 0 => break,
                                                c if db_f == 0 && is_ident_byte(c) => {
                                                    let we = cur_f;
                                                    while cur_f > 0
                                                        && roles[cur_f - 1] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[cur_f - 1])
                                                    {
                                                        cur_f -= 1;
                                                    }
                                                    if !is_member_dot_before(cur_f)
                                                        && matches!(
                                                            &bytes[cur_f..=we],
                                                            b"import" | b"export"
                                                        )
                                                    {
                                                        is_decl_lit_asi = true;
                                                        break;
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                }
                            } else if roles[pe] == ByteRole::LiveCode
                                && matches!(bytes[pe], b'=' | b'|' | b'&' | b'?' | b':')
                            {
                                // `[R30-A-CRIT-03]` & `[R32-B-CRIT-03]` Part B: Verify statement-head `[export] type <Ident> = ...`
                                // (allowing conditional types `? "..." : "..."` while forbidding `,` and `let`/`const`/`var`)!
                                let mut cur_t = pe;
                                let mut dp_t = 0i32;
                                let mut db_t = 0i32;
                                let mut dk_t = 0i32;
                                let mut first_stmt_word: Option<(usize, usize)> = None;
                                let mut saw_eq_top = bytes[pe] == b'=';
                                let mut bad_punct = false;
                                while cur_t > 0 {
                                    cur_t -= 1;
                                    if roles[cur_t] != ByteRole::LiveCode {
                                        continue;
                                    }
                                    match bytes[cur_t] {
                                        b')' => dp_t += 1,
                                        b'(' => {
                                            if dp_t == 0 {
                                                bad_punct = true;
                                                break;
                                            }
                                            dp_t -= 1;
                                        }
                                        b'}' => {
                                            if dp_t == 0 && db_t == 0 && dk_t == 0 {
                                                break;
                                            }
                                            db_t += 1;
                                        }
                                        b'{' => {
                                            if db_t == 0 {
                                                bad_punct = true;
                                                break;
                                            }
                                            db_t -= 1;
                                        }
                                        b']' => dk_t += 1,
                                        b'[' => {
                                            if dk_t == 0 {
                                                bad_punct = true;
                                                break;
                                            }
                                            dk_t -= 1;
                                        }
                                        b';' if dp_t == 0 && db_t == 0 && dk_t == 0 => break,
                                        b',' if dp_t == 0 && db_t == 0 && dk_t == 0 => {
                                            bad_punct = true;
                                            break;
                                        }
                                        b'=' if dp_t == 0 && db_t == 0 && dk_t == 0 => {
                                            saw_eq_top = true;
                                        }
                                        c if dp_t == 0
                                            && db_t == 0
                                            && dk_t == 0
                                            && is_ident_byte(c) =>
                                        {
                                            let we = cur_t;
                                            while cur_t > 0
                                                && roles[cur_t - 1] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[cur_t - 1])
                                            {
                                                cur_t -= 1;
                                            }
                                            if matches!(
                                                &bytes[cur_t..=we],
                                                b"let" | b"const" | b"var"
                                            ) {
                                                bad_punct = true;
                                                break;
                                            }
                                            first_stmt_word = Some((cur_t, we));
                                        }
                                        _ => {}
                                    }
                                }
                                if !bad_punct && saw_eq_top {
                                    if let Some((tw_s, tw_e)) = first_stmt_word {
                                        let kw = &bytes[tw_s..=tw_e];
                                        if !is_member_dot_before(tw_s) {
                                            let type_kw_end_opt: Option<usize> = if kw == b"type" {
                                                Some(tw_e)
                                            } else if kw == b"export" {
                                                // `[R31-A-CRIT-02]` Vector B: Skip BOTH whitespace and `ByteRole::Comment` after `export`!
                                                let mut nx_t = tw_e + 1;
                                                while nx_t < ls
                                                    && (roles[nx_t] == ByteRole::Comment
                                                        || (roles[nx_t] == ByteRole::LiveCode
                                                            && bytes[nx_t].is_ascii_whitespace()))
                                                {
                                                    nx_t += 1;
                                                }
                                                if nx_t + 4 <= ls
                                                    && &bytes[nx_t..nx_t + 4] == b"type"
                                                    && (nx_t + 4 == ls
                                                        || !is_ident_byte(bytes[nx_t + 4]))
                                                {
                                                    Some(nx_t + 3)
                                                } else {
                                                    None
                                                }
                                            } else {
                                                None
                                            };
                                            // `[R31-B-CRIT-04]`: Require `[no LineTerminator here] <AliasIdent> [=]` after `type`
                                            // (rejecting `type = "10"\n/ 2;` and `type == "10"\n/ 2;`!)
                                            if let Some(tk_end) = type_kw_end_opt {
                                                let mut ak = tk_end + 1;
                                                while ak < ls
                                                    && (roles[ak] == ByteRole::Comment
                                                        || (roles[ak] == ByteRole::LiveCode
                                                            && bytes[ak].is_ascii_whitespace()))
                                                {
                                                    ak += 1;
                                                }
                                                if ak < ls
                                                    && !has_js_line_term_between(bytes, tk_end, ak)
                                                    && roles[ak] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[ak])
                                                    && !bytes[ak].is_ascii_digit()
                                                {
                                                    while ak < ls
                                                        && roles[ak] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[ak])
                                                    {
                                                        ak += 1;
                                                    }
                                                    // Skip optional generic `<...>` type parameter list on alias name
                                                    while ak < ls
                                                        && (roles[ak] == ByteRole::Comment
                                                            || (roles[ak] == ByteRole::LiveCode
                                                                && bytes[ak].is_ascii_whitespace()))
                                                    {
                                                        ak += 1;
                                                    }
                                                    if ak < ls
                                                        && roles[ak] == ByteRole::LiveCode
                                                        && bytes[ak] == b'<'
                                                    {
                                                        // `[R33-A-CRIT-04]` #2: Skip `=>` arrows and nested `() [] {}` inside `<...>`!
                                                        let mut ad = 1usize;
                                                        let mut bd = 0usize;
                                                        let mut pd = 0usize;
                                                        let mut kd = 0usize;
                                                        ak += 1;
                                                        while ak < ls && ad > 0 {
                                                            if roles[ak] == ByteRole::LiveCode {
                                                                if bytes[ak] == b'='
                                                                    && ak + 1 < ls
                                                                    && roles[ak + 1]
                                                                        == ByteRole::LiveCode
                                                                    && bytes[ak + 1] == b'>'
                                                                {
                                                                    ak += 2;
                                                                    continue;
                                                                }
                                                                match bytes[ak] {
                                                                    b'{' => bd += 1,
                                                                    b'}' => {
                                                                        bd = bd.saturating_sub(1);
                                                                    }
                                                                    b'(' => pd += 1,
                                                                    b')' => {
                                                                        pd = pd.saturating_sub(1);
                                                                    }
                                                                    b'[' => kd += 1,
                                                                    b']' => {
                                                                        kd = kd.saturating_sub(1);
                                                                    }
                                                                    b'<' if bd == 0
                                                                        && pd == 0
                                                                        && kd == 0 =>
                                                                    {
                                                                        ad += 1;
                                                                    }
                                                                    b'>' if bd == 0
                                                                        && pd == 0
                                                                        && kd == 0 =>
                                                                    {
                                                                        ad -= 1;
                                                                    }
                                                                    _ => {}
                                                                }
                                                            }
                                                            ak += 1;
                                                        }
                                                    }
                                                    while ak < ls
                                                        && (roles[ak] == ByteRole::Comment
                                                            || (roles[ak] == ByteRole::LiveCode
                                                                && bytes[ak].is_ascii_whitespace()))
                                                    {
                                                        ak += 1;
                                                    }
                                                    if ak < ls
                                                        && roles[ak] == ByteRole::LiveCode
                                                        && bytes[ak] == b'='
                                                        && bytes.get(ak + 1) != Some(&b'=')
                                                        && bytes.get(ak + 1) != Some(&b'>')
                                                    {
                                                        is_decl_lit_asi = true;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        is_decl_lit_asi
                    } else {
                        false
                    }
                }
                Some(p) => {
                    let pb = bytes[p];
                    if pb == b')' {
                        let mut pd = 1usize;
                        let mut q = p;
                        while q > 0 && pd > 0 {
                            q -= 1;
                            if roles[q] == ByteRole::LiveCode {
                                if bytes[q] == b')' {
                                    pd += 1;
                                } else if bytes[q] == b'(' {
                                    pd -= 1;
                                }
                            }
                        }
                        if pd == 0 {
                            if let Some(ke) = prev_live_pos_before(q) {
                                if roles[ke] == ByteRole::LiveCode && is_ident_byte(bytes[ke]) {
                                    let mut ks = ke;
                                    while ks > 0
                                        && roles[ks - 1] == ByteRole::LiveCode
                                        && is_ident_byte(bytes[ks - 1])
                                    {
                                        ks -= 1;
                                    }
                                    if is_member_dot_before(ks) {
                                        false
                                    } else if matches!(
                                        &bytes[ks..=ke],
                                        b"if" | b"while" | b"for" | b"with"
                                    ) {
                                        true
                                    } else if &bytes[ks..=ke] == b"await" {
                                        if let Some(fe) = prev_live_pos_before(ks) {
                                            if roles[fe] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[fe])
                                            {
                                                let mut fs = fe;
                                                while fs > 0
                                                    && roles[fs - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[fs - 1])
                                                {
                                                    fs -= 1;
                                                }
                                                !is_member_dot_before(fs)
                                                    && &bytes[fs..=fe] == b"for"
                                            } else {
                                                false
                                            }
                                        } else {
                                            false
                                        }
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if pb == b']' {
                        false
                    } else if pb == b'}' {
                        match js_closed_braces.get(&p).copied() {
                            Some(JsBraceKind::StatementOrDecl) | None => true,
                            Some(JsBraceKind::ArrowBody) => has_js_line_term_between(bytes, p, i),
                            Some(JsBraceKind::ExprValue | JsBraceKind::TemplateHole) => false,
                        }
                    } else if is_ident_byte(pb) {
                        let mut ks = p;
                        while ks > 0
                            && roles[ks - 1] == ByteRole::LiveCode
                            && is_ident_byte(bytes[ks - 1])
                        {
                            ks -= 1;
                        }
                        if is_member_dot_before(ks) {
                            false
                        } else if &bytes[ks..=p] == b"of" {
                            is_inside_for_header(ks, &resolve_ay_at)
                        } else if &bytes[ks..=p] == b"await" || &bytes[ks..=p] == b"yield" {
                            let (aw, yl) = resolve_ay_at(ks);
                            if &bytes[ks..=p] == b"await" {
                                aw
                            } else {
                                yl
                            }
                        } else if matches!(&bytes[ks..=p], b"break" | b"continue") {
                            has_js_line_term_between(bytes, p, i)
                        } else if has_js_line_term_between(bytes, p, i)
                            && prev_live_pos_before(ks).is_some_and(|bke| {
                                !has_js_line_term_between(bytes, bke, ks)
                                    && roles[bke] == ByteRole::LiveCode
                                    && is_ident_byte(bytes[bke])
                                    && {
                                        let mut bks = bke;
                                        while bks > 0
                                            && roles[bks - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[bks - 1])
                                        {
                                            bks -= 1;
                                        }
                                        !is_member_dot_before(bks)
                                            && matches!(&bytes[bks..=bke], b"break" | b"continue")
                                    }
                            })
                        {
                            true
                        } else {
                            matches!(
                                &bytes[ks..=p],
                                b"return"
                                    | b"throw"
                                    | b"case"
                                    | b"delete"
                                    | b"void"
                                    | b"typeof"
                                    | b"instanceof"
                                    | b"in"
                                    | b"new"
                                    | b"else"
                                    | b"do"
                            )
                        }
                    } else {
                        let (cur_aw_here, cur_yl_here) = resolve_ay_at(p.saturating_sub(1));
                        let rparen_closed_ctrl_header = |rp: usize| -> bool {
                            let mut pd = 1usize;
                            let mut q = rp;
                            while q > 0 && pd > 0 {
                                q -= 1;
                                if roles[q] == ByteRole::LiveCode {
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
                            let Some(ke) = prev_live_pos_before(q) else {
                                return false;
                            };
                            if roles[ke] != ByteRole::LiveCode || !is_ident_byte(bytes[ke]) {
                                return false;
                            }
                            let mut ks = ke;
                            while ks > 0
                                && roles[ks - 1] == ByteRole::LiveCode
                                && is_ident_byte(bytes[ks - 1])
                            {
                                ks -= 1;
                            }
                            if is_member_dot_before(ks) {
                                false
                            } else if matches!(&bytes[ks..=ke], b"if" | b"while" | b"for" | b"with")
                            {
                                true
                            } else if &bytes[ks..=ke] == b"await" {
                                prev_live_pos_before(ks).is_some_and(|fe| {
                                    roles[fe] == ByteRole::LiveCode && is_ident_byte(bytes[fe]) && {
                                        let mut fs = fe;
                                        while fs > 0
                                            && roles[fs - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[fs - 1])
                                        {
                                            fs -= 1;
                                        }
                                        !is_member_dot_before(fs) && &bytes[fs..=fe] == b"for"
                                    }
                                })
                            } else {
                                false
                            }
                        };
                        let is_ts_postfix_nonnull = pb == b'!'
                            && prev_live_pos_before(p).is_some_and(|bp0| {
                                !has_js_line_term_between(bytes, bp0, p)
                                    && (roles[bp0] == ByteRole::Literal
                                        || (roles[bp0] == ByteRole::LiveCode && {
                                            let b0 = bytes[bp0];
                                            b0 == b']'
                                                || (b0 == b')' && !rparen_closed_ctrl_header(bp0))
                                                || (b0 == b'}'
                                                    && js_closed_braces.get(&bp0)
                                                        == Some(&JsBraceKind::ExprValue))
                                                || (is_ident_byte(b0) && {
                                                    let mut ws = bp0;
                                                    while ws > 0
                                                        && roles[ws - 1] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[ws - 1])
                                                    {
                                                        ws -= 1;
                                                    }
                                                    is_member_dot_before(ws)
                                                        || (!matches!(
                                                            &bytes[ws..=bp0],
                                                            b"return"
                                                                | b"throw"
                                                                | b"case"
                                                                | b"typeof"
                                                                | b"void"
                                                                | b"delete"
                                                                | b"new"
                                                                | b"in"
                                                                | b"instanceof"
                                                                | b"of"
                                                                | b"else"
                                                                | b"do"
                                                                | b"export"
                                                        ) && !(&bytes[ws..=bp0] == b"await"
                                                            && cur_aw_here)
                                                            && !(&bytes[ws..=bp0] == b"yield"
                                                                && cur_yl_here))
                                                })
                                        }))
                            });
                        // `[R33-B-CRIT-03]` Part 2 & `[R34-A-CRIT-02]`/`[R34-B-CRIT-03]`:
                        // TypeScript generic assertion `x as Readonly<Array<number>> / 2` or
                        // `x as number | Readonly<number> / 2` ends in `>`/`>>` closing `<...>` after `as`/`satisfies`!
                        let is_ts_as_generic_close = pb == b'>'
                            && !(p > 0
                                && roles[p - 1] == ByteRole::LiveCode
                                && bytes[p - 1] == b'=')
                            && bytes.get(p + 1) != Some(&b'=')
                            && {
                                let mut ad = 1i32;
                                let mut bd = 0i32;
                                let mut pd = 0i32;
                                let mut kd = 0i32;
                                let mut cur_g = p;
                                let mut open_lt: Option<usize> = None;
                                let mut saw_q_or_colon_top = false;
                                while cur_g > 0 && ad > 0 {
                                    cur_g -= 1;
                                    if roles[cur_g] != ByteRole::LiveCode {
                                        continue;
                                    }
                                    if cur_g > 0
                                        && bytes[cur_g] == b'>'
                                        && roles[cur_g - 1] == ByteRole::LiveCode
                                        && bytes[cur_g - 1] == b'='
                                    {
                                        cur_g -= 1;
                                        continue;
                                    }
                                    match bytes[cur_g] {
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
                                            && cur_g > 0
                                            && roles[cur_g - 1] == ByteRole::LiveCode
                                            && bytes[cur_g - 1] == b'&' =>
                                        {
                                            break;
                                        }
                                        b'|' if bd == 0
                                            && pd == 0
                                            && kd == 0
                                            && cur_g > 0
                                            && roles[cur_g - 1] == ByteRole::LiveCode
                                            && bytes[cur_g - 1] == b'|' =>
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
                                                open_lt = Some(cur_g);
                                                break;
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                open_lt.is_some_and(|lt_pos| {
                                    // `[R35-A-HIGH-02]`: `?` or `:` at `(bd == 0, pd == 0, kd == 0)` inside `<...>`
                                    // is only legal in a TS conditional type `T extends U ? A : B`, which MUST contain `extends`!
                                    if saw_q_or_colon_top {
                                        let mut has_ext = false;
                                        let mut ei = lt_pos + 1;
                                        while ei + 7 <= p {
                                            if roles[ei] == ByteRole::LiveCode
                                                && &bytes[ei..ei + 7] == b"extends"
                                                && !is_ident_byte(bytes[ei - 1])
                                                && !is_ident_byte(bytes[ei + 7])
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
                                    // Immediately before `<TypeArgs>` MUST be a non-primitive generic type identifier!
                                    let Some(first_te) = prev_live_pos_before(lt_pos) else {
                                        return false;
                                    };
                                    if roles[first_te] != ByteRole::LiveCode
                                        || !is_ident_byte(bytes[first_te])
                                    {
                                        return false;
                                    }
                                    let mut first_ts = first_te;
                                    while first_ts > 0
                                        && roles[first_ts - 1] == ByteRole::LiveCode
                                        && is_ident_byte(bytes[first_ts - 1])
                                    {
                                        first_ts -= 1;
                                    }
                                    if !is_member_dot_before(first_ts)
                                        && matches!(
                                            &bytes[first_ts..=first_te],
                                            b"number"
                                                | b"string"
                                                | b"boolean"
                                                | b"void"
                                                | b"any"
                                                | b"unknown"
                                                | b"never"
                                                | b"null"
                                                | b"undefined"
                                                | b"bigint"
                                                | b"symbol"
                                                | b"object"
                                                | b"as"
                                                | b"satisfies"
                                                | b"return"
                                                | b"let"
                                                | b"const"
                                                | b"var"
                                                | b"function"
                                                | b"if"
                                                | b"while"
                                                | b"for"
                                        )
                                    {
                                        return false;
                                    }
                                    // Walk backward across type expressions (`Ident`, `.`, `|`, `&`, `[]`, `()`, `{}`, `<...>`)
                                    // to verify an enclosing `as` / `satisfies` keyword!
                                    let mut cur_t = prev_live_pos_before(first_ts);
                                    let mut prev_was_dot = false;
                                    let mut prev_was_digits = false;
                                    while let Some(te) = cur_t {
                                        if roles[te] == ByteRole::Literal {
                                            let mut ls = te;
                                            while ls > 0 && roles[ls - 1] == ByteRole::Literal {
                                                ls -= 1;
                                            }
                                            prev_was_dot = false;
                                            prev_was_digits = false;
                                            cur_t = prev_live_pos_before(ls);
                                            continue;
                                        }
                                        if roles[te] != ByteRole::LiveCode {
                                            return false;
                                        }
                                        let tb = bytes[te];
                                        if tb == b'.' {
                                            prev_was_dot = true;
                                            prev_was_digits = false;
                                            cur_t = prev_live_pos_before(te);
                                            continue;
                                        }
                                        if matches!(tb, b'|' | b'&') {
                                            prev_was_dot = false;
                                            prev_was_digits = false;
                                            cur_t = prev_live_pos_before(te);
                                            continue;
                                        }
                                        if tb == b'-' && prev_was_digits {
                                            prev_was_dot = false;
                                            prev_was_digits = false;
                                            cur_t = prev_live_pos_before(te);
                                            continue;
                                        }
                                        if matches!(tb, b']' | b')' | b'}' | b'>') {
                                            prev_was_dot = false;
                                            prev_was_digits = false;
                                            let (open_ch, close_ch) = match tb {
                                                b']' => (b'[', b']'),
                                                b')' => (b'(', b')'),
                                                b'}' => (b'{', b'}'),
                                                _ => (b'<', b'>'),
                                            };
                                            if tb == b'>'
                                                && te > 0
                                                && roles[te - 1] == ByteRole::LiveCode
                                                && bytes[te - 1] == b'='
                                            {
                                                cur_t = prev_live_pos_before(te - 1);
                                                continue;
                                            }
                                            let mut d = 1i32;
                                            let mut q = te;
                                            while q > 0 && d > 0 {
                                                q -= 1;
                                                if roles[q] == ByteRole::LiveCode {
                                                    if close_ch == b'>'
                                                        && q > 0
                                                        && bytes[q] == b'>'
                                                        && roles[q - 1] == ByteRole::LiveCode
                                                        && bytes[q - 1] == b'='
                                                    {
                                                        q -= 1;
                                                        continue;
                                                    }
                                                    if bytes[q] == close_ch {
                                                        d += 1;
                                                    } else if bytes[q] == open_ch {
                                                        d -= 1;
                                                    } else if bytes[q] == b';' {
                                                        return false;
                                                    }
                                                }
                                            }
                                            if d != 0 {
                                                return false;
                                            }
                                            cur_t = prev_live_pos_before(q);
                                            continue;
                                        }
                                        if is_ident_byte(tb) || tb.is_ascii_digit() {
                                            let mut ts = te;
                                            while ts > 0
                                                && roles[ts - 1] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[ts - 1])
                                            {
                                                ts -= 1;
                                            }
                                            // `[R35-B-CRIT-02]`: `as`/`satisfies` MUST NOT be followed by `.` (`as.Box`)
                                            // or preceded by `.` (`obj.as`), and MUST follow a same-line value-ending token!
                                            if !prev_was_dot
                                                && !is_member_dot_before(ts)
                                                && matches!(&bytes[ts..=te], b"as" | b"satisfies")
                                            {
                                                let Some(pe) = prev_live_pos_before(ts) else {
                                                    return false;
                                                };
                                                if has_js_line_term_between(bytes, pe, ts) {
                                                    return false;
                                                }
                                                if roles[pe] == ByteRole::Literal {
                                                    return true;
                                                }
                                                if roles[pe] != ByteRole::LiveCode {
                                                    return false;
                                                }
                                                let pb_val = bytes[pe];
                                                if matches!(pb_val, b')' | b']' | b'}' | b'!')
                                                    || pb_val.is_ascii_digit()
                                                {
                                                    return true;
                                                }
                                                if is_ident_byte(pb_val) {
                                                    let mut ps = pe;
                                                    while ps > 0
                                                        && roles[ps - 1] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[ps - 1])
                                                    {
                                                        ps -= 1;
                                                    }
                                                    return !matches!(
                                                        &bytes[ps..=pe],
                                                        b"return"
                                                            | b"throw"
                                                            | b"case"
                                                            | b"delete"
                                                            | b"void"
                                                            | b"typeof"
                                                            | b"await"
                                                            | b"yield"
                                                            | b"new"
                                                            | b"in"
                                                            | b"instanceof"
                                                            | b"of"
                                                            | b"else"
                                                            | b"do"
                                                            | b"let"
                                                            | b"const"
                                                            | b"var"
                                                            | b"function"
                                                            | b"if"
                                                            | b"while"
                                                            | b"for"
                                                            | b"as"
                                                            | b"satisfies"
                                                            | b"extends"
                                                    );
                                                }
                                                return false;
                                            }
                                            if !is_member_dot_before(ts)
                                                && matches!(
                                                    &bytes[ts..=te],
                                                    b"return"
                                                        | b"let"
                                                        | b"const"
                                                        | b"var"
                                                        | b"function"
                                                        | b"if"
                                                        | b"while"
                                                        | b"for"
                                                )
                                            {
                                                return false;
                                            }
                                            prev_was_dot = false;
                                            prev_was_digits =
                                                bytes[ts..=te].iter().all(u8::is_ascii_digit);
                                            cur_t = prev_live_pos_before(ts);
                                            continue;
                                        }
                                        return false;
                                    }
                                    false
                                })
                            };
                        !((pb == b'.' && p > 0 && bytes[p - 1].is_ascii_digit())
                            || is_ts_postfix_nonnull
                            || is_ts_as_generic_close
                            || ((pb == b'+' || pb == b'-')
                                && is_js_postfix_inc_dec_at(&roles, p, cur_aw_here, cur_yl_here)))
                    }
                }
            };
            if is_js_regex {
                roles[i] = ByteRole::Literal;
                i += 1;
                let mut in_class = false;
                let mut closed_re = false;
                while i < n {
                    if bytes[i] == b'\n'
                        || bytes[i] == b'\r'
                        || (i + 2 < n
                            && bytes[i] == 0xE2
                            && bytes[i + 1] == 0x80
                            && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9))
                    {
                        break;
                    }
                    roles[i] = ByteRole::Literal;
                    if bytes[i] == b'\\'
                        && i + 1 < n
                        && bytes[i + 1] != b'\n'
                        && bytes[i + 1] != b'\r'
                        && !(i + 3 < n
                            && bytes[i + 1] == 0xE2
                            && bytes[i + 2] == 0x80
                            && (bytes[i + 3] == 0xA8 || bytes[i + 3] == 0xA9))
                    {
                        roles[i + 1] = ByteRole::Literal;
                        i += 2;
                        continue;
                    }
                    if bytes[i] == b'[' {
                        in_class = true;
                        i += 1;
                        continue;
                    }
                    if bytes[i] == b']' {
                        in_class = false;
                        i += 1;
                        continue;
                    }
                    if bytes[i] == b'/' && !in_class {
                        closed_re = true;
                        i += 1;
                        while i < n && bytes[i].is_ascii_alphabetic() {
                            roles[i] = ByteRole::Literal;
                            i += 1;
                        }
                        break;
                    }
                    i += 1;
                }
                if !closed_re {
                    had_unclosed_lit = true;
                }
                continue;
            }
        }

        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let quote = bytes[i];
            roles[i] = ByteRole::Literal;
            i += 1;
            let mut closed_q = false;
            while i < n {
                if bytes[i] == b'\n' || bytes[i] == b'\r' {
                    break;
                }
                roles[i] = ByteRole::Literal;
                if bytes[i] == b'\\' && i + 1 < n {
                    if lang == SourceLang::CSharp13
                        && (bytes[i + 1] == b'\n' || bytes[i + 1] == b'\r')
                    {
                        i += 1;
                        break;
                    }
                    if lang == SourceLang::Cpp20 {
                        let mut ws = i + 1;
                        while ws < n && matches!(bytes[ws], b' ' | b'\t' | 0x0B | 0x0C) {
                            ws += 1;
                        }
                        if ws < n && bytes[ws] == b'\n' {
                            for r in &mut roles[i..=ws] {
                                *r = ByteRole::Literal;
                            }
                            i = ws + 1;
                            continue;
                        } else if ws + 1 < n && bytes[ws] == b'\r' && bytes[ws + 1] == b'\n' {
                            for r in &mut roles[i..=ws + 1] {
                                *r = ByteRole::Literal;
                            }
                            i = ws + 2;
                            continue;
                        }
                    }
                    if i + 2 < n && bytes[i + 1] == b'\r' && bytes[i + 2] == b'\n' {
                        roles[i + 1] = ByteRole::Literal;
                        roles[i + 2] = ByteRole::Literal;
                        i += 3;
                    } else {
                        roles[i + 1] = ByteRole::Literal;
                        i += 2;
                    }
                    continue;
                }
                if bytes[i] == quote {
                    closed_q = true;
                    i += 1;
                    break;
                }
                i += 1;
            }
            if !closed_q {
                had_unclosed_lit = true;
            }
            continue;
        }
        if lang == SourceLang::Js {
            if is_ident_byte(bytes[i]) {
                let id_start = i;
                while i < n && is_ident_byte(bytes[i]) {
                    i += 1;
                }
                let w = &bytes[id_start..i];
                if w == b"export" || w == b"import" {
                    let mut dc = id_start;
                    let after_dot = loop {
                        if dc == 0 {
                            break false;
                        }
                        dc -= 1;
                        if roles[dc] == ByteRole::Comment
                            || (roles[dc] == ByteRole::LiveCode && bytes[dc].is_ascii_whitespace())
                        {
                            continue;
                        }
                        if roles[dc] == ByteRole::LiveCode && bytes[dc] == b'.' {
                            // `[R29-B-CRIT-04]`: Exclude `...` spread (`{ ...import.meta }`) and trailing decimal point
                            // of numeric literals (`1.\nexport` / `1.\nimport.meta`)!
                            let is_spread = dc >= 2
                                && roles[dc - 1] == ByteRole::LiveCode
                                && bytes[dc - 1] == b'.'
                                && roles[dc - 2] == ByteRole::LiveCode
                                && bytes[dc - 2] == b'.';
                            let is_num_trailing_dot = if !is_spread
                                && dc > 0
                                && roles[dc - 1] == ByteRole::LiveCode
                                && bytes[dc - 1].is_ascii_digit()
                            {
                                let mut ns = dc - 1;
                                while ns > 0
                                    && roles[ns - 1] == ByteRole::LiveCode
                                    && (bytes[ns - 1].is_ascii_digit() || bytes[ns - 1] == b'_')
                                {
                                    ns -= 1;
                                }
                                ns == 0
                                    || roles[ns - 1] != ByteRole::LiveCode
                                    || !(is_ident_byte(bytes[ns - 1]) || bytes[ns - 1] == b'.')
                            } else {
                                false
                            };
                            break !is_spread && !is_num_trailing_dot;
                        }
                        break false;
                    };
                    if !after_dot {
                        let skip_ws_and_comments_from = |mut cur: usize| -> usize {
                            let mut saw_line_term = false;
                            while cur < n {
                                if bytes[cur].is_ascii_whitespace() {
                                    if bytes[cur] == b'\n' || bytes[cur] == b'\r' {
                                        saw_line_term = true;
                                    }
                                    cur += 1;
                                } else if cur + 2 < n
                                    && bytes[cur] == 0xE2
                                    && bytes[cur + 1] == 0x80
                                    && (bytes[cur + 2] == 0xA8 || bytes[cur + 2] == 0xA9)
                                {
                                    saw_line_term = true;
                                    cur += 3;
                                } else if cur + 1 < n
                                    && bytes[cur] == b'/'
                                    && bytes[cur + 1] == b'/'
                                {
                                    cur += 2;
                                    while cur < n && bytes[cur] != b'\n' && bytes[cur] != b'\r' {
                                        cur += 1;
                                    }
                                } else if cur + 1 < n
                                    && bytes[cur] == b'/'
                                    && bytes[cur + 1] == b'*'
                                {
                                    cur += 2;
                                    while cur + 1 < n
                                        && !(bytes[cur] == b'*' && bytes[cur + 1] == b'/')
                                    {
                                        if bytes[cur] == b'\n' || bytes[cur] == b'\r' {
                                            saw_line_term = true;
                                        }
                                        cur += 1;
                                    }
                                    cur = (cur + 2).min(n);
                                } else if !js_file_is_esm
                                    && cur + 3 < n
                                    && &bytes[cur..cur + 4] == b"<!--"
                                {
                                    // `[R29-B-CRIT-05]`: Skip Classic-Script Annex B.1.1 `<!--` single-line comments!
                                    cur += 4;
                                    while cur < n && bytes[cur] != b'\n' && bytes[cur] != b'\r' {
                                        cur += 1;
                                    }
                                } else if !js_file_is_esm
                                    && saw_line_term
                                    && cur + 2 < n
                                    && &bytes[cur..cur + 3] == b"-->"
                                {
                                    cur += 3;
                                    while cur < n && bytes[cur] != b'\n' && bytes[cur] != b'\r' {
                                        cur += 1;
                                    }
                                } else {
                                    break;
                                }
                            }
                            cur
                        };
                        let nx = skip_ws_and_comments_from(i);
                        // `[R28-A-CRIT-04]`: `import.meta` (`ECMA-262` §13.3.12) is strictly ES-Module-only at ANY depth!
                        if w == b"import" && nx < n && bytes[nx] == b'.' {
                            let after_dot_nx = skip_ws_and_comments_from(nx + 1);
                            if after_dot_nx + 4 <= n
                                && &bytes[after_dot_nx..after_dot_nx + 4] == b"meta"
                                && (after_dot_nx + 4 == n
                                    || !is_ident_byte(bytes[after_dot_nx + 4]))
                            {
                                saw_top_esm = true;
                            }
                        }
                        let is_ident_or_uesc = |pos: usize| -> bool {
                            is_ident_byte(bytes[pos])
                                || (bytes[pos] == b'\\' && pos + 1 < n && bytes[pos + 1] == b'u')
                        };
                        if js_brace_stack.is_empty()
                            && js_pb_depth == 0
                            && js_tmpl_brace_stack.is_empty()
                            && nx < n
                            && ((w == b"export"
                                && (matches!(bytes[nx], b'*' | b'{') || is_ident_or_uesc(nx)))
                                || (w == b"import"
                                    && (matches!(bytes[nx], b'"' | b'\'' | b'*' | b'{')
                                        || is_ident_or_uesc(nx))))
                        {
                            saw_top_esm = true;
                        }
                    }
                }
                continue;
            }
            if bytes[i] == b'(' || bytes[i] == b'[' {
                js_pb_depth += 1;
                i += 1;
                continue;
            }
            if bytes[i] == b')' || bytes[i] == b']' {
                js_pb_depth = js_pb_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            if i + 1 < n && bytes[i] == b'=' && bytes[i + 1] == b'>' {
                // Look ahead past whitespace and comments: if not `{`, push a concise arrow frame!
                let mut nx = i + 2;
                while nx < n {
                    if bytes[nx].is_ascii_whitespace() {
                        nx += 1;
                    } else if nx + 1 < n && bytes[nx] == b'/' && bytes[nx + 1] == b'/' {
                        nx += 2;
                        while nx < n && bytes[nx] != b'\n' && bytes[nx] != b'\r' {
                            nx += 1;
                        }
                    } else if nx + 1 < n && bytes[nx] == b'/' && bytes[nx + 1] == b'*' {
                        nx += 2;
                        while nx + 1 < n && !(bytes[nx] == b'*' && bytes[nx + 1] == b'/') {
                            nx += 1;
                        }
                        nx = (nx + 2).min(n);
                    } else {
                        break;
                    }
                }
                if nx >= n || bytes[nx] != b'{' {
                    let prev_lv_a = |start_idx: usize| -> Option<usize> {
                        let mut cur = start_idx;
                        while cur > 0 {
                            cur -= 1;
                            if roles[cur] == ByteRole::Comment
                                || (roles[cur] == ByteRole::LiveCode
                                    && bytes[cur].is_ascii_whitespace())
                            {
                                continue;
                            }
                            return Some(cur);
                        }
                        None
                    };
                    let is_dot_a = |ident_start: usize| -> bool {
                        if let Some(d) = prev_lv_a(ident_start) {
                            if roles[d] == ByteRole::LiveCode && bytes[d] == b'.' {
                                let is_sp = d >= 2
                                    && roles[d - 1] == ByteRole::LiveCode
                                    && bytes[d - 1] == b'.'
                                    && roles[d - 2] == ByteRole::LiveCode
                                    && bytes[d - 2] == b'.';
                                return !is_sp;
                            }
                        }
                        false
                    };
                    let mut arrow_async = false;
                    if let Some(abp) = prev_lv_a(i) {
                        let mut acur = abp;
                        let mut dp = 0i32;
                        let mut db = 0i32;
                        let mut dk = 0i32;
                        let mut da = 0i32;
                        loop {
                            if roles[acur] == ByteRole::LiveCode {
                                match bytes[acur] {
                                    b')' => dp += 1,
                                    b'(' => {
                                        if dp > 0 {
                                            dp -= 1;
                                            if dp == 0 && db == 0 && dk == 0 && da == 0 {
                                                if let Some(pe) = prev_lv_a(acur) {
                                                    if roles[pe] == ByteRole::LiveCode
                                                        && is_ident_byte(bytes[pe])
                                                    {
                                                        let mut ps = pe;
                                                        while ps > 0
                                                            && roles[ps - 1] == ByteRole::LiveCode
                                                            && is_ident_byte(bytes[ps - 1])
                                                        {
                                                            ps -= 1;
                                                        }
                                                        if !is_dot_a(ps)
                                                            && &bytes[ps..=pe] == b"async"
                                                            && !has_js_line_term_between(
                                                                bytes, pe, acur,
                                                            )
                                                        {
                                                            arrow_async = true;
                                                        }
                                                    }
                                                }
                                                break;
                                            }
                                        } else {
                                            break;
                                        }
                                    }
                                    b'}' => db += 1,
                                    b'{' => {
                                        if db == 0 {
                                            break;
                                        }
                                        db -= 1;
                                    }
                                    b']' => dk += 1,
                                    b'[' => {
                                        if dk == 0 {
                                            break;
                                        }
                                        dk -= 1;
                                    }
                                    b'>' if dp == 0 && db == 0 && dk == 0 => {
                                        if acur > 0
                                            && roles[acur - 1] == ByteRole::LiveCode
                                            && bytes[acur - 1] == b'='
                                        {
                                            break;
                                        }
                                        da += 1;
                                    }
                                    b'<' if dp == 0 && db == 0 && dk == 0 => {
                                        if da > 0 {
                                            da -= 1;
                                        } else {
                                            break;
                                        }
                                    }
                                    b':' if dp == 0 && db == 0 && dk == 0 => {
                                        da = 0;
                                    }
                                    b';' | b'=' | b',' if dp == 0 && db == 0 && dk == 0 => break,
                                    _ if dp == 0
                                        && db == 0
                                        && dk == 0
                                        && da == 0
                                        && acur == abp
                                        && is_ident_byte(bytes[acur]) =>
                                    {
                                        let mut ps = acur;
                                        while ps > 0
                                            && roles[ps - 1] == ByteRole::LiveCode
                                            && is_ident_byte(bytes[ps - 1])
                                        {
                                            ps -= 1;
                                        }
                                        if let Some(pe2) = prev_lv_a(ps) {
                                            if roles[pe2] == ByteRole::LiveCode
                                                && is_ident_byte(bytes[pe2])
                                            {
                                                let mut ps2 = pe2;
                                                while ps2 > 0
                                                    && roles[ps2 - 1] == ByteRole::LiveCode
                                                    && is_ident_byte(bytes[ps2 - 1])
                                                {
                                                    ps2 -= 1;
                                                }
                                                if !is_dot_a(ps2)
                                                    && &bytes[ps2..=pe2] == b"async"
                                                    && !has_js_line_term_between(bytes, pe2, ps)
                                                {
                                                    arrow_async = true;
                                                }
                                                break;
                                            } else if roles[pe2] == ByteRole::LiveCode
                                                && matches!(
                                                    bytes[pe2],
                                                    b':' | b'|' | b'&' | b'>' | b']'
                                                )
                                            {
                                                acur = ps;
                                            } else {
                                                break;
                                            }
                                        } else {
                                            break;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if acur == 0 {
                                break;
                            }
                            acur -= 1;
                        }
                    }
                    js_concise_arrow_stack.push(JsConciseArrowFrame {
                        arrow_pos: i,
                        base_brace_len: js_brace_stack.len(),
                        base_pb_depth: js_pb_depth,
                        ternary_depth: 0,
                        is_async: arrow_async,
                    });
                }
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    if !js_tmpl_brace_stack.is_empty() {
        had_unclosed_lit = true;
    }
    (roles, saw_top_esm, had_unclosed_lit)
}

/// True iff `ch` is a Trojan-Source bidi control or AnTT-forbidden invisible format codepoint.
#[inline]
pub fn is_trojan_bidi_or_invisible_format(ch: char) -> bool {
    let u = ch as u32;
    matches!(
        u,
        0x0080..=0x009F
            | 0x061C
            | 0x200E
            | 0x200F
            | 0x2028..=0x202E
            | 0x2065..=0x206F
            | 0x00AD
            | 0x034F
            | 0x180B..=0x180F
            | 0x200B..=0x200D
            | 0x2060..=0x2064
            | 0xFE00..=0xFE0F
            | 0xFEFF
            | 0x115F
            | 0x1160
            | 0x2800
            | 0x3164
            | 0xFFA0
            | 0xFFF9..=0xFFFB
            | 0xE0001
            | 0xE0020..=0xE007F
            | 0xE0100..=0xE01EF
    )
}

/// True iff `ch` is a Unicode Private-Use codepoint.
#[inline]
pub fn is_private_use_codepoint(ch: char) -> bool {
    let u = ch as u32;
    matches!(u, 0xE000..=0xF8FF | 0xF0000..=0xFFFFD | 0x100000..=0x10FFFD)
}

/// Single invisible/Trojan character finding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InvisibleViolation {
    /// 1-based line number.
    pub line_no: usize,
    /// Unicode scalar value.
    pub codepoint: u32,
    /// Whether the violation occurred in `LiveCode`.
    pub in_live_code: bool,
    /// Diagnostic explanation.
    pub detail: String,
}

/// Summary of auditing a source buffer with `audit_invisible_characters`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct InvisibleAuditOutcome {
    /// True iff buffer starts with UTF-8 BOM `U+FEFF`.
    pub has_initial_bom: bool,
    /// Violations detected (`empty` when clean).
    pub violations: Vec<InvisibleViolation>,
}

/// Audit `src` under Rattle/AnTT's `invisible-characters` rules.
/// Audit `src` for BOM, bare CR, line splices, bidi/zero-width/PUA characters, and non-ASCII live code.
pub fn audit_invisible_characters(
    label: &str,
    src: &str,
    roles: &[ByteRole],
    disable_gate_fault: bool,
) -> InvisibleAuditOutcome {
    audit_invisible_characters_for_lang(label, src, roles, SourceLang::Cpp20, disable_gate_fault)
}

/// Language-aware invisible-character & physical line-splice audit (`[R38-A-MED-02]`):
/// C++20/C# 13 forbid physical `\\\n` / `\\\r\n` across all contexts (C++20 Phase-2 splicing),
/// whereas ECMA-262 JS permits `\\\n` / `\\\r\n` inside `StringLiteral` (`LineContinuation`) and `Comment`.
pub fn audit_invisible_characters_for_lang(
    label: &str,
    src: &str,
    roles: &[ByteRole],
    lang: SourceLang,
    disable_gate_fault: bool,
) -> InvisibleAuditOutcome {
    let has_initial_bom = src.as_bytes().starts_with(&[0xEF, 0xBB, 0xBF]);
    if disable_gate_fault {
        return InvisibleAuditOutcome {
            has_initial_bom,
            violations: Vec::new(),
        };
    }
    let mut violations = Vec::new();
    let mut line_no = 1usize;
    for (byte_idx, ch) in src.char_indices() {
        if ch == '\n' {
            line_no += 1;
            continue;
        }
        if byte_idx == 0 && ch == '\u{FEFF}' {
            continue;
        }
        let role = roles.get(byte_idx).copied().unwrap_or(ByteRole::LiveCode);
        let u = ch as u32;
        if role == ByteRole::LiveCode && u > 0x7F {
            violations.push(InvisibleViolation {
                line_no,
                codepoint: u,
                in_live_code: true,
                detail: format!(
                    "{label}:{line_no}: non-ASCII/homoglyph codepoint U+{u:04X} in live code"
                ),
            });
            continue;
        }
        if is_trojan_bidi_or_invisible_format(ch) || is_private_use_codepoint(ch) {
            violations.push(InvisibleViolation {
                line_no,
                codepoint: u,
                in_live_code: role == ByteRole::LiveCode,
                detail: format!(
                    "{label}:{line_no}: forbidden Trojan/invisible/PUA codepoint U+{u:04X}"
                ),
            });
        }
        if ch == '\r' && src.as_bytes().get(byte_idx + 1).copied() != Some(b'\n') {
            violations.push(InvisibleViolation {
                line_no,
                codepoint: 0x0D,
                in_live_code: role == ByteRole::LiveCode,
                detail: format!(
                    "{label}:{line_no}: bare CR (0x0D without LF) line-terminator smuggling forbidden"
                ),
            });
            continue;
        }
        let js_benign_line_cont =
            lang == SourceLang::Js && matches!(role, ByteRole::Literal | ByteRole::Comment);
        if ch == '\\' && role == ByteRole::LiveCode {
            violations.push(InvisibleViolation {
                line_no,
                codepoint: 0x5C,
                in_live_code: true,
                detail: format!(
                    "{label}:{line_no}: backslash escape/splice in live code (`\\uXXXX` / `\\\\\\n`) is forbidden"
                ),
            });
            continue;
        }
        if !js_benign_line_cont && ch == '\\' {
            let sb = src.as_bytes();
            let mut k = byte_idx + 1;
            if lang == SourceLang::Cpp20 {
                while k < sb.len() && matches!(sb[k], b' ' | b'\t' | 0x0B | 0x0C) {
                    k += 1;
                }
            }
            if sb.get(k).copied() == Some(b'\n')
                || (sb.get(k).copied() == Some(b'\r') && sb.get(k + 1).copied() == Some(b'\n'))
            {
                violations.push(InvisibleViolation {
                    line_no,
                    codepoint: 0x5C,
                    in_live_code: role == ByteRole::LiveCode,
                    detail: format!(
                        "{label}:{line_no}: physical backslash-newline line splicing is forbidden"
                    ),
                });
            }
        }
        if matches!(u, 0..=0x08 | 0x0B | 0x0C | 0x0E..=0x1F | 0x7F) && role == ByteRole::LiveCode {
            violations.push(InvisibleViolation {
                line_no,
                codepoint: u,
                in_live_code: true,
                detail: format!("{label}:{line_no}: forbidden control byte 0x{u:02X} in live code"),
            });
        }
    }
    InvisibleAuditOutcome {
        has_initial_bom,
        violations,
    }
}
