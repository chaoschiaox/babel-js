//! Deterministic lexer for the Typed JavaScript subset and token-level TypeScript
//! type-annotation stripper for Node.js differential execution.

/// Token kinds recognized by the Typed JavaScript subset lexer.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Keywords
    Let,
    Const,
    Function,
    Return,
    If,
    Else,
    While,
    For,
    Break,
    Continue,
    True,
    False,
    Type,
    // Explicitly refused keywords (tokenized so parser/checker emits exact diagnostics)
    Var,
    Eval,
    Async,
    Await,
    With,
    Yield,
    Delete,
    New,
    Class,
    // Literals & identifiers
    Num(f64),
    Str(String),
    Ident(String),
    // Punctuation & operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Colon,
    Semi,
    Comma,
    Dot,
    Question,
    Arrow,    // =>
    Assign,   // =
    StrictEq, // ===
    StrictNe, // !==
    LooseEq,  // == (refused)
    LooseNe,  // != (refused)
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Bang,
    Tilde,
    AndAnd,
    OrOr,
    Amp,
    Pipe,
    Caret,
    Shl,  // <<
    Shr,  // >>
    UShr, // >>>
    Eof,
}

/// Source token with 1-based line number.
#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    /// Kind of token.
    pub kind: TokenKind,
    /// Raw slice from source.
    pub lexeme: String,
    /// 1-based source line.
    pub line: usize,
}

/// Tokenize Typed JavaScript source text into a vector of `Token`s ending in `TokenKind::Eof`.
pub fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    Ok(tokenize_with_spans(src)?
        .into_iter()
        .map(|(t, _, _)| t)
        .collect())
}

/// Parse an unsigned ECMA-262 decimal literal into an exact IEEE-754 `binary64` (`f64`),
/// normalizing arbitrary-length mantissas/exponents (`> 10^6` zeros) before `dec2flt`.
pub(crate) fn parse_ecma262_decimal_f64(lex: &str) -> Result<f64, String> {
    if lex.len() <= 64 {
        return lex.parse::<f64>().map_err(|e| e.to_string());
    }
    let (mant, exp10): (&str, i128) = match lex.find(['e', 'E']) {
        None => (lex, 0),
        Some(ep) => {
            let m = &lex[..ep];
            let eraw = &lex[ep + 1..];
            let (eneg, edigits) = if let Some(r) = eraw.strip_prefix('-') {
                (true, r)
            } else if let Some(r) = eraw.strip_prefix('+') {
                (false, r)
            } else {
                (false, eraw)
            };
            if edigits.is_empty() || !edigits.bytes().all(|b| b.is_ascii_digit()) {
                return Err("Invalid exponent".to_string());
            }
            let etrim = edigits.trim_start_matches('0');
            let ev: i128 = if etrim.is_empty() {
                0
            } else if etrim.len() > 18 {
                1_000_000_000_000
            } else {
                etrim.parse::<i128>().map_err(|e| e.to_string())?
            };
            (m, if eneg { -ev } else { ev })
        }
    };
    let (ipart, fpart) = match mant.split_once('.') {
        None => (mant, ""),
        Some((ip, fp)) => {
            if fp.contains('.') {
                return Err("Multiple decimal points".to_string());
            }
            (ip, fp)
        }
    };
    if (ipart.is_empty() && fpart.is_empty())
        || !ipart.bytes().all(|b| b.is_ascii_digit())
        || !fpart.bytes().all(|b| b.is_ascii_digit())
    {
        return Err("Invalid mantissa digits".to_string());
    }
    let mut sig: Vec<u8> = Vec::new();
    for &b in ipart.as_bytes().iter().chain(fpart.as_bytes().iter()) {
        if sig.is_empty() && b == b'0' {
            continue;
        }
        sig.push(b);
    }
    if sig.is_empty() {
        return Ok(0.0);
    }
    let sci_exp10: i128 = exp10 - (fpart.len() as i128) + (sig.len() as i128) - 1;
    if sci_exp10 > 309 {
        return Ok(f64::INFINITY);
    }
    if sci_exp10 < -325 {
        return Ok(0.0);
    }
    let mut norm = String::with_capacity(sig.len().min(1105) + 16);
    norm.push(sig[0] as char);
    if sig.len() > 1 {
        norm.push('.');
        let limit = sig.len().min(1100);
        for &b in &sig[1..limit] {
            norm.push(b as char);
        }
        if sig.len() > 1100 && sig[1100..].iter().any(|&b| b != b'0') {
            norm.push('1');
        }
    }
    norm.push('e');
    norm.push_str(&sci_exp10.to_string());
    norm.parse::<f64>().map_err(|e| e.to_string())
}

fn tokenize_with_spans(src: &str) -> Result<Vec<(Token, usize, usize)>, String> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut line = 1usize;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b == b'\r' {
            line += 1;
            i += 1;
            if i < len && bytes[i] == b'\n' {
                i += 1;
            }
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // ECMA-262 §12.3 `<LS>` (`U+2028`) and `<PS>` (`U+2029`) `LineTerminator`s (`[R21-A-CRIT-06]`)
        if b == 0xE2
            && i + 2 < len
            && bytes[i + 1] == 0x80
            && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9)
        {
            line += 1;
            i += 3;
            continue;
        }
        // Line comment `// ...` (terminates at `<LF>`, `<CR>`, `<LS>` `U+2028`, or `<PS>` `U+2029`!)
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' && bytes[i] != b'\r' {
                if bytes[i] == 0xE2
                    && i + 2 < len
                    && bytes[i + 1] == 0x80
                    && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9)
                {
                    break;
                }
                i += 1;
            }
            continue;
        }
        // Block comment `/* ... */`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    line += 1;
                } else if bytes[i] == b'\r' {
                    line += 1;
                    if i + 1 < len && bytes[i + 1] == b'\n' {
                        i += 1;
                    }
                } else if bytes[i] == 0xE2
                    && i + 2 < len
                    && bytes[i + 1] == 0x80
                    && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9)
                {
                    line += 1;
                    i += 3;
                    continue;
                }
                i += 1;
            }
            if i + 1 >= len {
                return Err(format!("Line {line}: Unterminated block comment"));
            }
            i += 2;
            continue;
        }
        // String literal `"..."` or `'...'`
        if b == b'"' || b == b'\'' {
            let quote = b;
            let start = i;
            i += 1;
            let mut val = String::new();
            while i < len && bytes[i] != quote {
                if bytes[i] == b'\\' {
                    i += 1;
                    if i >= len {
                        return Err(format!("Line {line}: Unterminated string escape"));
                    }
                    match bytes[i] {
                        b'n' => {
                            val.push('\n');
                            i += 1;
                        }
                        b't' => {
                            val.push('\t');
                            i += 1;
                        }
                        b'r' => {
                            val.push('\r');
                            i += 1;
                        }
                        b'b' => {
                            val.push('\u{0008}');
                            i += 1;
                        }
                        b'f' => {
                            val.push('\u{000C}');
                            i += 1;
                        }
                        b'v' => {
                            val.push('\u{000B}');
                            i += 1;
                        }
                        b'0' => {
                            if i + 1 < len && bytes[i + 1].is_ascii_digit() {
                                return Err(format!(
                                    "Line {line}: Legacy octal escape '\\0{}' forbidden in strict mode",
                                    bytes[i + 1] as char
                                ));
                            }
                            val.push('\0');
                            i += 1;
                        }
                        b'1'..=b'9' => {
                            return Err(format!(
                                "Line {line}: Legacy octal/decimal escape '\\{}' forbidden in strict mode",
                                bytes[i] as char
                            ));
                        }
                        b'x' => {
                            if i + 2 >= len
                                || !bytes[i + 1..i + 3].iter().all(u8::is_ascii_hexdigit)
                            {
                                return Err(format!(
                                    "Line {line}: Invalid or truncated \\xHH hex escape"
                                ));
                            }
                            let hex = &src[i + 1..i + 3];
                            let code = u8::from_str_radix(hex, 16).unwrap();
                            val.push(code as char);
                            i += 3;
                        }
                        b'u' => {
                            if i + 1 < len && bytes[i + 1] == b'{' {
                                let close_rel = src[i + 2..].find('}').ok_or_else(|| {
                                    format!("Line {line}: Unterminated \\u{{...}} escape")
                                })?;
                                let hex = &src[i + 2..i + 2 + close_rel];
                                if hex.is_empty()
                                    || hex.len() > 6
                                    || !hex.bytes().all(|hb| hb.is_ascii_hexdigit())
                                {
                                    return Err(format!(
                                        "Line {line}: Invalid \\u{{{hex}}} code-point escape"
                                    ));
                                }
                                let cp = u32::from_str_radix(hex, 16).unwrap();
                                let ch = char::from_u32(cp).ok_or_else(|| {
                                    format!("Line {line}: Out-of-range Unicode scalar \\u{{{hex}}}")
                                })?;
                                val.push(ch);
                                i += 3 + close_rel;
                            } else {
                                if i + 4 >= len
                                    || !bytes[i + 1..i + 5].iter().all(u8::is_ascii_hexdigit)
                                {
                                    return Err(format!(
                                        "Line {line}: Invalid 4-digit \\uXXXX escape"
                                    ));
                                }
                                let hi = u16::from_str_radix(&src[i + 1..i + 5], 16).unwrap();
                                i += 5;
                                if (0xD800..=0xDBFF).contains(&hi) {
                                    if i + 5 < len
                                        && bytes[i] == b'\\'
                                        && bytes[i + 1] == b'u'
                                        && bytes[i + 2..i + 6].iter().all(u8::is_ascii_hexdigit)
                                    {
                                        let lo =
                                            u16::from_str_radix(&src[i + 2..i + 6], 16).unwrap();
                                        if (0xDC00..=0xDFFF).contains(&lo) {
                                            let combined = 0x10000
                                                + ((u32::from(hi - 0xD800)) << 10)
                                                + u32::from(lo - 0xDC00);
                                            val.push(char::from_u32(combined).unwrap());
                                            i += 6;
                                            continue;
                                        }
                                    }
                                    return Err(format!(
                                        "Line {line}: Lone high UTF-16 surrogate \\u{hi:04x}"
                                    ));
                                }
                                if (0xDC00..=0xDFFF).contains(&hi) {
                                    return Err(format!(
                                        "Line {line}: Lone low UTF-16 surrogate \\u{hi:04x}"
                                    ));
                                }
                                val.push(char::from_u32(u32::from(hi)).unwrap());
                            }
                        }
                        b'\\' => {
                            val.push('\\');
                            i += 1;
                        }
                        b'"' => {
                            val.push('"');
                            i += 1;
                        }
                        b'\'' => {
                            val.push('\'');
                            i += 1;
                        }
                        b'\n' => {
                            line += 1;
                            i += 1;
                        }
                        b'\r' => {
                            line += 1;
                            if i + 1 < len && bytes[i + 1] == b'\n' {
                                i += 2;
                            } else {
                                i += 1;
                            }
                        }
                        _ => {
                            let ch = src[i..].chars().next().unwrap();
                            if ch == '\u{2028}' || ch == '\u{2029}' {
                                line += 1;
                            } else {
                                val.push(ch);
                            }
                            i += ch.len_utf8();
                        }
                    }
                } else {
                    if bytes[i] == b'\n' || bytes[i] == b'\r' {
                        return Err(format!(
                            "Line {line}: Unescaped line terminator inside string literal"
                        ));
                    }
                    let ch = src[i..].chars().next().unwrap();
                    val.push(ch);
                    i += ch.len_utf8();
                }
            }
            if i >= len {
                return Err(format!("Line {line}: Unterminated string literal"));
            }
            i += 1;
            tokens.push((
                Token {
                    kind: TokenKind::Str(val),
                    lexeme: src[start..i].to_string(),
                    line,
                },
                start,
                i,
            ));
            continue;
        }
        // Numeric literal
        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < len && bytes[i + 1].is_ascii_digit() {
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let bad_lex = &src[start..i];
                return Err(format!(
                    "Line {line}: StrictModeLeadingZeroNumericLiteralForbidden: '{bad_lex}'"
                ));
            }
            while i < len && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < len && bytes[i] == b'.' && (i + 1 < len && bytes[i + 1].is_ascii_digit()) {
                i += 1;
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            if i < len && (bytes[i] == b'e' || bytes[i] == b'E') {
                i += 1;
                if i < len && (bytes[i] == b'+' || bytes[i] == b'-') {
                    i += 1;
                }
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            let lex = &src[start..i];
            let num: f64 = parse_ecma262_decimal_f64(lex)
                .map_err(|e| format!("Line {line}: Invalid number '{lex}': {e}"))?;
            tokens.push((
                Token {
                    kind: TokenKind::Num(num),
                    lexeme: lex.to_string(),
                    line,
                },
                start,
                i,
            ));
            continue;
        }
        // Identifier or keyword
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            let start = i;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
            }
            let lex = &src[start..i];
            let kind = match lex {
                "let" => TokenKind::Let,
                "const" => TokenKind::Const,
                "function" => TokenKind::Function,
                "return" => TokenKind::Return,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "while" => TokenKind::While,
                "for" => TokenKind::For,
                "break" => TokenKind::Break,
                "continue" => TokenKind::Continue,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "type" => TokenKind::Type,
                "var" => TokenKind::Var,
                "eval" => TokenKind::Eval,
                "async" => TokenKind::Async,
                "await" => TokenKind::Await,
                "with" => TokenKind::With,
                "yield" => TokenKind::Yield,
                "delete" => TokenKind::Delete,
                "new" => TokenKind::New,
                "class" => TokenKind::Class,
                _ => TokenKind::Ident(lex.to_string()),
            };
            tokens.push((
                Token {
                    kind,
                    lexeme: lex.to_string(),
                    line,
                },
                start,
                i,
            ));
            continue;
        }

        // Multi-char operators first (checked on `bytes` under ECMAScript maximal-munch rules!)
        if i + 3 < len && &bytes[i..i + 4] == b">>>=" {
            return Err(format!(
                "Line {line}: Compound assignment operator '>>>=' is not in Typed JS subset"
            ));
        }
        if i + 2 < len {
            let tri = &bytes[i..i + 3];
            if matches!(
                tri,
                b"<<=" | b">>=" | b"**=" | b"&&=" | b"||=" | b"??=" | b"..."
            ) {
                let s = std::str::from_utf8(tri).unwrap_or("...");
                return Err(format!(
                    "Line {line}: Operator '{s}' is not in the verified Typed JS subset"
                ));
            }
            let tri_kind = match tri {
                b"===" => Some((TokenKind::StrictEq, "===")),
                b"!==" => Some((TokenKind::StrictNe, "!==")),
                b">>>" => Some((TokenKind::UShr, ">>>")),
                _ => None,
            };
            if let Some((kind, lex)) = tri_kind {
                tokens.push((
                    Token {
                        kind,
                        lexeme: lex.to_string(),
                        line,
                    },
                    i,
                    i + 3,
                ));
                i += 3;
                continue;
            }
        }
        if i + 1 < len {
            let duo = &bytes[i..i + 2];
            if matches!(
                duo,
                b"++"
                    | b"--"
                    | b"**"
                    | b"+="
                    | b"-="
                    | b"*="
                    | b"/="
                    | b"%="
                    | b"&="
                    | b"|="
                    | b"^="
                    | b"??"
                    | b"?."
            ) {
                let s = std::str::from_utf8(duo).unwrap_or("op");
                return Err(format!(
                    "Line {line}: Operator '{s}' is not in the verified Typed JS subset (use explicit assignment / binary expressions)"
                ));
            }
            let duo_kind = match duo {
                b"=>" => Some((TokenKind::Arrow, "=>")),
                b"==" => Some((TokenKind::LooseEq, "==")),
                b"!=" => Some((TokenKind::LooseNe, "!=")),
                b"<=" => Some((TokenKind::Le, "<=")),
                b">=" => Some((TokenKind::Ge, ">=")),
                b"&&" => Some((TokenKind::AndAnd, "&&")),
                b"||" => Some((TokenKind::OrOr, "||")),
                b"<<" => Some((TokenKind::Shl, "<<")),
                b">>" => Some((TokenKind::Shr, ">>")),
                _ => None,
            };
            if let Some((kind, lex)) = duo_kind {
                tokens.push((
                    Token {
                        kind,
                        lexeme: lex.to_string(),
                        line,
                    },
                    i,
                    i + 2,
                ));
                i += 2;
                continue;
            }
        }

        if !b.is_ascii() {
            let ch = src[i..].chars().next().unwrap_or('\u{FFFD}');
            return Err(format!(
                "Line {line}: Non-ASCII character U+{:04X} in live code",
                ch as u32
            ));
        }

        let single_kind = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b':' => TokenKind::Colon,
            b';' => TokenKind::Semi,
            b',' => TokenKind::Comma,
            b'.' => TokenKind::Dot,
            b'?' => TokenKind::Question,
            b'=' => TokenKind::Assign,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'/' => TokenKind::Slash,
            b'%' => TokenKind::Percent,
            b'!' => TokenKind::Bang,
            b'~' => TokenKind::Tilde,
            b'&' => TokenKind::Amp,
            b'|' => TokenKind::Pipe,
            b'^' => TokenKind::Caret,
            other => {
                return Err(format!(
                    "Line {line}: Unexpected character '{}'",
                    other as char
                ));
            }
        };
        tokens.push((
            Token {
                kind: single_kind,
                lexeme: (b as char).to_string(),
                line,
            },
            i,
            i + 1,
        ));
        i += 1;
    }

    tokens.push((
        Token {
            kind: TokenKind::Eof,
            lexeme: String::new(),
            line,
        },
        len,
        len,
    ));
    Ok(tokens)
}

/// Strip TypeScript type annotations and `type Alias = ...;` declarations from a valid
/// Typed JavaScript program, producing standard ES2015+ JavaScript runnable on Node.js.
///
/// Built by printing a parsed `JsProgram` back to canonical ES2015+ JavaScript so ternary
/// `:` and object-literal `:` are never confused with `: Type` annotations!
pub fn strip_types_for_node(prog: &crate::frontend::JsProgram) -> String {
    use crate::frontend::{JsBinOp, JsExpr, JsStmt, JsUnOp};

    fn emit_expr(e: &JsExpr) -> String {
        match e {
            JsExpr::Num(n) => {
                if n.is_nan() {
                    "NaN".to_string()
                } else if n.is_infinite() {
                    if n.is_sign_positive() {
                        "Infinity".to_string()
                    } else {
                        "(-Infinity)".to_string()
                    }
                } else if *n == 0.0 && n.is_sign_negative() {
                    "-0.0".to_string()
                } else if *n < 0.0 {
                    format!("(-{})", crate::ir::fmt_js_num(-*n))
                } else {
                    crate::ir::fmt_js_num(*n)
                }
            }
            JsExpr::Bool(b) => b.to_string(),
            JsExpr::Str(s) => {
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
                            || matches!(c, '\u{007F}' | '\u{0085}' | '\u{2028}' | '\u{2029}') =>
                        {
                            use std::fmt::Write as _;
                            let _ = write!(lit, "\\u{:04x}", c as u32);
                        }
                        c => lit.push(c),
                    }
                }
                lit.push('"');
                lit
            }
            JsExpr::Ident(id) => id.clone(),
            JsExpr::Unary { op, expr } => {
                let sym = match op {
                    JsUnOp::Neg => "-",
                    JsUnOp::Not => "!",
                    JsUnOp::BitNot => "~",
                };
                format!("({sym}({}))", emit_expr(expr))
            }
            JsExpr::Binary { op, lhs, rhs } => {
                let sym = match op {
                    JsBinOp::Add => "+",
                    JsBinOp::Sub => "-",
                    JsBinOp::Mul => "*",
                    JsBinOp::Div => "/",
                    JsBinOp::Rem => "%",
                    JsBinOp::StrictEq => "===",
                    JsBinOp::StrictNe => "!==",
                    JsBinOp::Lt => "<",
                    JsBinOp::Le => "<=",
                    JsBinOp::Gt => ">",
                    JsBinOp::Ge => ">=",
                    JsBinOp::And => "&&",
                    JsBinOp::Or => "||",
                    JsBinOp::BitAnd => "&",
                    JsBinOp::BitOr => "|",
                    JsBinOp::BitXor => "^",
                    JsBinOp::Shl => "<<",
                    JsBinOp::Shr => ">>",
                    JsBinOp::UShr => ">>>",
                };
                format!("(({}) {sym} ({}))", emit_expr(lhs), emit_expr(rhs))
            }
            JsExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => format!(
                "(({}) ? ({}) : ({}))",
                emit_expr(cond),
                emit_expr(then_e),
                emit_expr(else_e)
            ),
            JsExpr::Call { callee, args } => {
                let a: Vec<String> = args.iter().map(emit_expr).collect();
                format!("({})({})", emit_expr(callee), a.join(", "))
            }
            JsExpr::ArrayLit(elems) => {
                let items: Vec<String> = elems.iter().map(emit_expr).collect();
                format!("[{}]", items.join(", "))
            }
            JsExpr::RecordLit(fields) => {
                let kv: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", emit_expr(v)))
                    .collect();
                format!("({{ {} }})", kv.join(", "))
            }
            JsExpr::Index { array, index } => {
                format!(
                    "__babel_arr_get({}, {})",
                    emit_expr(array),
                    emit_expr(index)
                )
            }
            JsExpr::Member { object, field } => format!("({}).{field}", emit_expr(object)),
            JsExpr::ArrowFn { params, body, .. } => {
                let ps: Vec<String> = params.iter().map(|(n, _)| n.clone()).collect();
                let mut out = format!("(({}) => {{\n", ps.join(", "));
                for st in body {
                    out.push_str(&emit_stmt(st, 2));
                }
                out.push_str("})");
                out
            }
        }
    }

    fn emit_stmt(s: &JsStmt, indent: usize) -> String {
        let pad = " ".repeat(indent);
        match s {
            JsStmt::VarDecl {
                name,
                mutable,
                init,
                ..
            } => {
                let kw = if *mutable { "let" } else { "const" };
                format!("{pad}{kw} {name} = {};\n", emit_expr(init))
            }
            JsStmt::Assign { name, value } => format!("{pad}{name} = {};\n", emit_expr(value)),
            JsStmt::IndexAssign {
                array,
                index,
                value,
            } => format!(
                "{pad}__babel_arr_set({}, {}, {});\n",
                emit_expr(array),
                emit_expr(index),
                emit_expr(value)
            ),
            JsStmt::MemberAssign {
                object,
                field,
                value,
            } => format!(
                "{pad}({}).{field} = {};\n",
                emit_expr(object),
                emit_expr(value)
            ),
            JsStmt::ArrayPush { array, value } => {
                format!("{pad}({}).push({});\n", emit_expr(array), emit_expr(value))
            }
            JsStmt::ConsoleLog(e) => format!("{pad}__babel_log({});\n", emit_expr(e)),
            JsStmt::ExprStmt(e) => format!("{pad}{};\n", emit_expr(e)),
            JsStmt::Block(stmts) => {
                let mut out = format!("{pad}{{\n");
                for st in stmts {
                    out.push_str(&emit_stmt(st, indent + 2));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            JsStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut out = format!("{pad}if ({}) {{\n", emit_expr(cond));
                for st in then_branch {
                    out.push_str(&emit_stmt(st, indent + 2));
                }
                if else_branch.is_empty() {
                    out.push_str(&format!("{pad}}}\n"));
                } else {
                    out.push_str(&format!("{pad}}} else {{\n"));
                    for st in else_branch {
                        out.push_str(&emit_stmt(st, indent + 2));
                    }
                    out.push_str(&format!("{pad}}}\n"));
                }
                out
            }
            JsStmt::While { cond, body } => {
                let mut out = format!("{pad}while ({}) {{\n", emit_expr(cond));
                for st in body {
                    out.push_str(&emit_stmt(st, indent + 2));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            JsStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                let init_s = match init.as_deref() {
                    Some(st) => emit_stmt(st, 0).trim().trim_end_matches(';').to_string(),
                    None => String::new(),
                };
                let step_s = match step.as_deref() {
                    Some(st) => emit_stmt(st, 0).trim().trim_end_matches(';').to_string(),
                    None => String::new(),
                };
                let mut out = format!("{pad}for ({init_s}; {}; {step_s}) {{\n", emit_expr(cond));
                for st in body {
                    out.push_str(&emit_stmt(st, indent + 2));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            JsStmt::Break => format!("{pad}break;\n"),
            JsStmt::Continue => format!("{pad}continue;\n"),
            JsStmt::Return(Some(e)) => format!("{pad}return {};\n", emit_expr(e)),
            JsStmt::Return(None) => format!("{pad}return;\n"),
        }
    }

    let mut script = String::from(
        r#""use strict";
const __babel_write_out = process.stdout.write.bind(process.stdout);
const __babel_write_err = process.stderr.write.bind(process.stderr);
const __babel_exit = process.exit.bind(process);
const __babel_String = String;
const __babel_Object_is = Object.is;
const __babel_Array_isArray = Array.isArray;
const __babel_Number_isFinite = Number.isFinite;
const __babel_Math_trunc = Math.trunc;
const __babel_RangeError = RangeError;
const __babel_log = (v) => __babel_write_out(__babel_String(v) + "\n");
const __babel_arr_get = (arr, idx) => {
  if (!__babel_Array_isArray(arr) || !__babel_Number_isFinite(idx) || idx < 0 || __babel_Math_trunc(idx) !== idx || idx >= arr.length) {
    __babel_write_err("Deterministic trap: array index out of bounds\n");
    __babel_exit(101);
  }
  return arr[idx];
};
const __babel_arr_set = (arr, idx, val) => {
  if (!__babel_Array_isArray(arr) || !__babel_Number_isFinite(idx) || idx < 0 || __babel_Math_trunc(idx) !== idx || idx >= arr.length) {
    __babel_write_err("Deterministic trap: array index out of bounds\n");
    __babel_exit(101);
  }
  arr[idx] = val;
};
try {
  const __ret = (() => {
"#,
    );
    for func in &prog.functions {
        let ps: Vec<String> = func.params.iter().map(|(n, _)| n.clone()).collect();
        script.push_str(&format!("function {}({}) {{\n", func.name, ps.join(", ")));
        for st in &func.body {
            script.push_str(&emit_stmt(st, 2));
        }
        script.push_str("}\n");
    }
    script.push_str(
        r#"    return main();
  })();
  const __ret_str = __babel_Object_is(__ret, -0) ? "-0" : __babel_String(__ret);
  __babel_write_out("__RETURN__:" + __ret_str + "\n");
} catch (__err) {
  if (__err instanceof __babel_RangeError) {
    __babel_write_err(__babel_String(__err.message || __err) + "\n");
    __babel_exit(102);
  }
  throw __err;
}
"#,
    );
    script
}

/// Zero-AST-reprint raw-source TypeScript type-annotation stripper for direct Node.js differential
/// execution: uses the exact parser-recorded type-token mask so every runtime token's raw lexeme
/// (string escapes, numeric literals, property ordering, ternaries, and arrows) is emitted verbatim!
pub fn strip_types_raw_source(raw_src: &str) -> Result<String, String> {
    let clean_src = raw_src.strip_prefix('\u{FEFF}').unwrap_or(raw_src);
    let spanned = tokenize_with_spans(clean_src)?;
    let toks: Vec<Token> = spanned.iter().map(|(t, _, _)| t.clone()).collect();
    let erased = crate::frontend::parser::parse_type_erasure_mask(&toks)?;

    // Blank ONLY erased type-annotation byte ranges `[start..end]` in `clean_src` to `' '`
    // (preserving exact raw whitespace, comments, newlines, and punctuator adjacency!).
    let mut erased_bytes = clean_src.as_bytes().to_vec();
    for (idx, (_, start, end)) in spanned.iter().enumerate() {
        if erased.get(idx).copied().unwrap_or(false) {
            for b in &mut erased_bytes[*start..*end] {
                if *b != b'\n' && *b != b'\r' {
                    *b = b' ';
                }
            }
        }
    }
    // ECMA-262 §15.3 `[no LineTerminator here]` before `=>`: if a return-type annotation was erased
    // immediately before `TokenKind::Arrow` (`=>`), collapse all whitespace/newlines/comments in
    // `(param_close.end .. arrow.start)` to `' '` so multiline `(...):\n number =>` never triggers ASI!
    for idx in 1..spanned.len() {
        if spanned[idx].0.kind == TokenKind::Arrow
            && !erased.get(idx).copied().unwrap_or(false)
            && erased.get(idx - 1).copied().unwrap_or(false)
        {
            let mut prev = idx - 1;
            while prev > 0 && erased.get(prev).copied().unwrap_or(false) {
                prev -= 1;
            }
            if !erased.get(prev).copied().unwrap_or(false) {
                let fill_start = spanned[prev].2;
                let fill_end = spanned[idx].1;
                if fill_start <= fill_end && fill_end <= erased_bytes.len() {
                    erased_bytes[fill_start..fill_end].fill(b' ');
                }
            }
        }
    }
    let body_exact =
        String::from_utf8(erased_bytes).map_err(|e| format!("UTF-8 span erasure failed: {e}"))?;

    let mut out = String::from(
        "\"use strict\";\nconst __babel_write_out = process.stdout.write.bind(process.stdout);\nconst __babel_write_err = process.stderr.write.bind(process.stderr);\nconst __babel_exit = process.exit.bind(process);\nconst __babel_String = String;\nconst __babel_Number = Number;\nconst __babel_Object_is = Object.is;\nconst __babel_Array_isArray = Array.isArray;\nconst __babel_RangeError = RangeError;\nconst __babel_orig_push = Array.prototype.push;\nlet __babel_in_push = 0;\nArray.prototype.push = function(...args) {\n  __babel_in_push++;\n  try { return __babel_orig_push.apply(this, args); } finally { __babel_in_push--; }\n};\nObject.setPrototypeOf(Array.prototype, new Proxy(Object.prototype, {\n  get(target, prop, receiver) {\n    if (__babel_Array_isArray(receiver) && typeof prop === \"string\") {\n      const n = __babel_Number(prop);\n      if (prop.trim() !== \"\" && (prop === \"NaN\" || prop === \"Infinity\" || prop === \"-Infinity\" || !__babel_Object_is(n, NaN))) {\n        __babel_write_err(\"Deterministic trap: array index out of bounds\\n\");\n        __babel_exit(101);\n      }\n    }\n    return Reflect.get(target, prop, receiver);\n  },\n  set(target, prop, val, receiver) {\n    if (__babel_in_push === 0 && __babel_Array_isArray(receiver) && typeof prop === \"string\") {\n      const n = __babel_Number(prop);\n      if (prop.trim() !== \"\" && (prop === \"NaN\" || prop === \"Infinity\" || prop === \"-Infinity\" || !__babel_Object_is(n, NaN))) {\n        __babel_write_err(\"Deterministic trap: array index out of bounds\\n\");\n        __babel_exit(101);\n      }\n    }\n    return Reflect.set(target, prop, val, receiver);\n  }\n}));\nconsole.log = (v) => __babel_write_out(__babel_String(v) + \"\\n\");\ntry {\n  const __ret = (() => {\n",
    );
    out.push_str(&body_exact);
    out.push_str(
        "\n    return main();\n  })();\n  const __ret_str = __babel_Object_is(__ret, -0) ? \"-0\" : __babel_String(__ret);\n  __babel_write_out(\"__RETURN__:\" + __ret_str + \"\\n\");\n} catch (__err) {\n  if (__err instanceof __babel_RangeError) {\n    __babel_write_err(__babel_String(__err.message || __err) + \"\\n\");\n    __babel_exit(102);\n  }\n  throw __err;\n}\n",
    );
    Ok(out)
}
