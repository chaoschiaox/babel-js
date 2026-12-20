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
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `// ...`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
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
                        b'n' => val.push('\n'),
                        b't' => val.push('\t'),
                        b'r' => val.push('\r'),
                        b'\\' => val.push('\\'),
                        b'"' => val.push('"'),
                        b'\'' => val.push('\''),
                        other => val.push(other as char),
                    }
                    i += 1;
                } else {
                    if bytes[i] == b'\n' {
                        return Err(format!("Line {line}: Newline inside string literal"));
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
            tokens.push(Token {
                kind: TokenKind::Str(val),
                lexeme: src[start..i].to_string(),
                line,
            });
            continue;
        }
        // Numeric literal
        if b.is_ascii_digit() {
            let start = i;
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
            let num: f64 = lex
                .parse()
                .map_err(|e| format!("Line {line}: Invalid number '{lex}': {e}"))?;
            tokens.push(Token {
                kind: TokenKind::Num(num),
                lexeme: lex.to_string(),
                line,
            });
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
            tokens.push(Token {
                kind,
                lexeme: lex.to_string(),
                line,
            });
            continue;
        }

        // Multi-char operators first
        if i + 2 < len {
            let tri = &src[i..i + 3];
            let tri_kind = match tri {
                "===" => Some(TokenKind::StrictEq),
                "!==" => Some(TokenKind::StrictNe),
                ">>>" => Some(TokenKind::UShr),
                _ => None,
            };
            if let Some(kind) = tri_kind {
                tokens.push(Token {
                    kind,
                    lexeme: tri.to_string(),
                    line,
                });
                i += 3;
                continue;
            }
        }
        if i + 1 < len {
            let duo = &src[i..i + 2];
            let duo_kind = match duo {
                "=>" => Some(TokenKind::Arrow),
                "==" => Some(TokenKind::LooseEq),
                "!=" => Some(TokenKind::LooseNe),
                "<=" => Some(TokenKind::Le),
                ">=" => Some(TokenKind::Ge),
                "&&" => Some(TokenKind::AndAnd),
                "||" => Some(TokenKind::OrOr),
                "<<" => Some(TokenKind::Shl),
                ">>" => Some(TokenKind::Shr),
                _ => None,
            };
            if let Some(kind) = duo_kind {
                tokens.push(Token {
                    kind,
                    lexeme: duo.to_string(),
                    line,
                });
                i += 2;
                continue;
            }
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
        tokens.push(Token {
            kind: single_kind,
            lexeme: (b as char).to_string(),
            line,
        });
        i += 1;
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        lexeme: String::new(),
        line,
    });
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
                if *n == 0.0 && n.is_sign_negative() {
                    "-0.0".to_string()
                } else if n.fract() == 0.0 && n.is_finite() && n.abs() < 1e15 {
                    format!("{n:.0}")
                } else {
                    format!("{n}")
                }
            }
            JsExpr::Bool(b) => b.to_string(),
            JsExpr::Str(s) => format!("{s:?}"),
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
                    Some(JsStmt::VarDecl { name, init, .. }) => {
                        format!("let {name} = {}", emit_expr(init))
                    }
                    Some(JsStmt::Assign { name, value }) => {
                        format!("{name} = {}", emit_expr(value))
                    }
                    _ => String::new(),
                };
                let step_s = match step.as_deref() {
                    Some(JsStmt::Assign { name, value }) => {
                        format!("{name} = {}", emit_expr(value))
                    }
                    _ => String::new(),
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
const __babel_log = (v) => process.stdout.write(String(v) + "\n");
const __babel_arr_get = (arr, idx) => {
  if (!Array.isArray(arr) || !Number.isFinite(idx) || idx < 0 || Math.trunc(idx) !== idx || idx >= arr.length) {
    process.stderr.write("Deterministic trap: array index out of bounds\n");
    process.exit(101);
  }
  return arr[idx];
};
const __babel_arr_set = (arr, idx, val) => {
  if (!Array.isArray(arr) || !Number.isFinite(idx) || idx < 0 || Math.trunc(idx) !== idx || idx >= arr.length) {
    process.stderr.write("Deterministic trap: array index out of bounds\n");
    process.exit(101);
  }
  arr[idx] = val;
};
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
        r#"try {
  const __ret = main();
  const __ret_str = Object.is(__ret, -0) ? "-0" : String(__ret);
  process.stdout.write("__RETURN__:" + __ret_str + "\n");
} catch (__err) {
  if (__err instanceof RangeError) {
    process.stderr.write(String(__err.message || __err) + "\n");
    process.exit(102);
  }
  throw __err;
}
"#,
    );
    script
}
