//! Recursive-descent parser for the Typed JavaScript subset.

use std::collections::HashMap;

use crate::frontend::ast::{
    JsBinOp, JsExpr, JsFunction, JsProgram, JsStmt, JsType, JsUnOp, TypeAlias,
};
use crate::frontend::lexer::{tokenize, Token, TokenKind};

/// Parse Typed JavaScript source code into a `JsProgram`, rejecting unsupported constructs
/// (`eval`, `Function`, `Proxy`, `Reflect`, `WeakRef`, `var`, `==`, `!=`, `with`, `async`, `class`)
/// with line-accurate error messages.
pub fn parse_program(src: &str) -> Result<JsProgram, String> {
    let tokens = tokenize(src)?;
    let erased = vec![false; tokens.len()];
    let mut parser = Parser {
        tokens,
        pos: 0,
        aliases: HashMap::new(),
        erased,
    };
    parser.parse_file()
}

/// Run the full Typed JavaScript recursive-descent parser on `tokens` and return a boolean mask
/// marking the exact token spans belonging to static type declarations and `: <Type>` annotations.
pub fn parse_type_erasure_mask(tokens: &[Token]) -> Result<Vec<bool>, String> {
    let erased = vec![false; tokens.len()];
    let mut parser = Parser {
        tokens: tokens.to_vec(),
        pos: 0,
        aliases: HashMap::new(),
        erased,
    };
    let _ = parser.parse_file()?;
    Ok(parser.erased)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    aliases: HashMap<String, JsType>,
    erased: Vec<bool>,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.tokens[self.pos].kind
    }

    fn peek_n(&self, offset: usize) -> &TokenKind {
        let idx = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[idx].kind
    }

    fn advance(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: &TokenKind) -> Result<Token, String> {
        let tok = self.peek().clone();
        if &tok.kind == expected {
            Ok(self.advance())
        } else {
            Err(format!(
                "Line {}: Expected {:?}, found '{}' ({:?})",
                tok.line, expected, tok.lexeme, tok.kind
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        let tok = self.peek().clone();
        match &tok.kind {
            TokenKind::Ident(s) => {
                let out = s.clone();
                self.advance();
                Ok(out)
            }
            TokenKind::Eval => Err(format!(
                "Line {}: Dynamic code evaluation ('eval') is explicitly refused in Typed JS subset",
                tok.line
            )),
            _ => Err(format!(
                "Line {}: Expected identifier, found '{}'",
                tok.line, tok.lexeme
            )),
        }
    }

    fn check_refused_ident(line: usize, name: &str) -> Result<(), String> {
        match name {
            "Function" | "Proxy" | "Reflect" | "WeakRef" | "FinalizationRegistry"
            | "SharedArrayBuffer" | "Atomics" | "Promise" => Err(format!(
                "Line {line}: Unsupported dynamic/reflective construct '{name}' is refused in Typed JS subset"
            )),
            _ => Ok(()),
        }
    }

    fn parse_file(&mut self) -> Result<JsProgram, String> {
        let mut type_aliases = Vec::new();
        let mut functions = Vec::new();

        while self.peek_kind() != &TokenKind::Eof {
            match self.peek_kind() {
                TokenKind::Type => {
                    let line = self.peek().line;
                    let alias = self.parse_type_alias()?;
                    if self.aliases.contains_key(&alias.name) {
                        return Err(format!(
                            "Line {line}: Duplicate type alias '{}'",
                            alias.name
                        ));
                    }
                    self.aliases.insert(alias.name.clone(), alias.ty.clone());
                    type_aliases.push(alias);
                }
                TokenKind::Function => {
                    functions.push(self.parse_function()?);
                }
                TokenKind::Async => {
                    let line = self.peek().line;
                    return Err(format!(
                        "Line {line}: 'async' functions are refused in Phase 1–5 Typed JS subset"
                    ));
                }
                TokenKind::Class => {
                    let line = self.peek().line;
                    return Err(format!(
                        "Line {line}: 'class' declarations are refused (use structural records and closures)"
                    ));
                }
                TokenKind::Var => {
                    let line = self.peek().line;
                    return Err(format!(
                        "Line {line}: 'var' hoisting is refused; use block-scoped 'let' or 'const'"
                    ));
                }
                _ => {
                    let tok = self.peek();
                    return Err(format!(
                        "Line {}: Expected top-level 'type' or 'function', found '{}'",
                        tok.line, tok.lexeme
                    ));
                }
            }
        }

        Ok(JsProgram {
            type_aliases,
            functions,
        })
    }

    fn mark_erased(&mut self, start: usize, end: usize) {
        let cap = end.min(self.erased.len());
        for slot in &mut self.erased[start..cap] {
            *slot = true;
        }
    }

    fn parse_type_alias(&mut self) -> Result<TypeAlias, String> {
        let start = self.pos;
        self.expect(&TokenKind::Type)?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::Assign)?;
        let mut ty = self.parse_type()?;
        if let JsType::Record { name: rec_name, .. } = &mut ty {
            if rec_name.is_none() {
                *rec_name = Some(name.clone());
            }
        }
        self.expect(&TokenKind::Semi)?;
        self.mark_erased(start, self.pos);
        Ok(TypeAlias { name, ty })
    }

    fn expect_type_gt(&mut self) -> Result<(), String> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Gt => {
                self.advance();
                Ok(())
            }
            TokenKind::Shr => {
                // Split `>>` in nested `Array<Array<T>>` without changing `self.tokens.len()`!
                self.tokens[self.pos].kind = TokenKind::Gt;
                self.tokens[self.pos].lexeme = ">".to_string();
                Ok(())
            }
            TokenKind::UShr => {
                // Split `>>>` in triple-nested `Array<Array<Array<T>>>` without changing `self.tokens.len()`!
                self.tokens[self.pos].kind = TokenKind::Shr;
                self.tokens[self.pos].lexeme = ">>".to_string();
                Ok(())
            }
            _ => Err(format!(
                "Line {}: Expected Gt, found '{}' ({:?})",
                tok.line, tok.lexeme, tok.kind
            )),
        }
    }

    fn parse_type(&mut self) -> Result<JsType, String> {
        let tok = self.peek().clone();
        let base = match &tok.kind {
            TokenKind::Ident(name) => {
                self.advance();
                match name.as_str() {
                    "number" => JsType::Number,
                    "boolean" => JsType::Boolean,
                    "string" => JsType::String,
                    "void" => JsType::Void,
                    "Array" => {
                        self.expect(&TokenKind::Lt)?;
                        let elem = self.parse_type()?;
                        self.expect_type_gt()?;
                        JsType::Array(Box::new(elem))
                    }
                    other => self
                        .aliases
                        .get(other)
                        .cloned()
                        .ok_or_else(|| format!("Line {}: Unknown type '{other}'", tok.line))?,
                }
            }
            TokenKind::LBrace => {
                self.advance();
                let mut fields = Vec::new();
                while self.peek_kind() != &TokenKind::RBrace {
                    let fname = self.expect_ident()?;
                    self.expect(&TokenKind::Colon)?;
                    let fty = self.parse_type()?;
                    fields.push((fname, fty));
                    let prev_line = self.tokens[self.pos - 1].line;
                    if self.peek_kind() == &TokenKind::Comma || self.peek_kind() == &TokenKind::Semi
                    {
                        self.advance();
                    } else if self.peek_kind() != &TokenKind::RBrace
                        && self.peek().line == prev_line
                    {
                        return Err(format!(
                            "Line {}: Expected ',', ';', or line terminator between record type fields",
                            self.peek().line
                        ));
                    }
                }
                self.expect(&TokenKind::RBrace)?;
                JsType::Record { name: None, fields }
            }
            TokenKind::LParen => {
                self.advance();
                let mut params = Vec::new();
                while self.peek_kind() != &TokenKind::RParen {
                    // `(x: T)` or `(T)`
                    let pty = if matches!(self.peek_kind(), TokenKind::Ident(_))
                        && self.peek_n(1) == &TokenKind::Colon
                    {
                        self.advance();
                        self.expect(&TokenKind::Colon)?;
                        self.parse_type()?
                    } else {
                        self.parse_type()?
                    };
                    params.push(pty);
                    if self.peek_kind() == &TokenKind::Comma {
                        self.advance();
                    }
                }
                self.expect(&TokenKind::RParen)?;
                self.expect(&TokenKind::Arrow)?;
                let ret = self.parse_type()?;
                JsType::Function {
                    params,
                    ret: Box::new(ret),
                }
            }
            _ => {
                return Err(format!(
                    "Line {}: Expected type annotation, found '{}'",
                    tok.line, tok.lexeme
                ));
            }
        };

        // Optional `T[]` suffix
        let mut result = base;
        while self.peek_kind() == &TokenKind::LBracket && self.peek_n(1) == &TokenKind::RBracket {
            self.advance();
            self.advance();
            result = JsType::Array(Box::new(result));
        }
        Ok(result)
    }

    fn parse_param_list(&mut self) -> Result<Vec<(String, JsType)>, String> {
        self.expect(&TokenKind::LParen)?;
        let mut params = Vec::new();
        while self.peek_kind() != &TokenKind::RParen {
            let pname = self.expect_ident()?;
            let colon_pos = self.pos;
            self.expect(&TokenKind::Colon)?;
            let pty = self.parse_type()?;
            self.mark_erased(colon_pos, self.pos);
            params.push((pname, pty));
            if self.peek_kind() == &TokenKind::Comma {
                self.advance();
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok(params)
    }

    fn parse_function(&mut self) -> Result<JsFunction, String> {
        self.expect(&TokenKind::Function)?;
        if self.peek_kind() == &TokenKind::Star {
            let line = self.peek().line;
            return Err(format!(
                "Line {line}: Generator functions ('function*') are refused in Typed JS subset"
            ));
        }
        let name = self.expect_ident()?;
        let params = self.parse_param_list()?;
        let ret_ty = if self.peek_kind() == &TokenKind::Colon {
            let colon_pos = self.pos;
            self.advance();
            let ty = self.parse_type()?;
            self.mark_erased(colon_pos, self.pos);
            ty
        } else {
            JsType::Void
        };
        let body = self.parse_block_stmts()?;
        Ok(JsFunction {
            name,
            params,
            ret_ty,
            body,
        })
    }

    fn parse_block_stmts(&mut self) -> Result<Vec<JsStmt>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while self.peek_kind() != &TokenKind::RBrace && self.peek_kind() != &TokenKind::Eof {
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<JsStmt, String> {
        let line = self.peek().line;
        match self.peek_kind() {
            TokenKind::Let | TokenKind::Const => {
                let mutable = self.advance().kind == TokenKind::Let;
                let name = self.expect_ident()?;
                let ty = if self.peek_kind() == &TokenKind::Colon {
                    let colon_pos = self.pos;
                    self.advance();
                    let parsed_ty = self.parse_type()?;
                    self.mark_erased(colon_pos, self.pos);
                    Some(parsed_ty)
                } else {
                    None
                };
                self.expect(&TokenKind::Assign)?;
                let init = self.parse_expr()?;
                self.expect(&TokenKind::Semi)?;
                Ok(JsStmt::VarDecl {
                    name,
                    mutable,
                    ty,
                    init,
                })
            }
            TokenKind::Var => Err(format!(
                "Line {line}: 'var' is refused in Typed JS subset; use 'let' or 'const'"
            )),
            TokenKind::With => Err(format!(
                "Line {line}: 'with' statement is refused in Typed JS subset"
            )),
            TokenKind::Delete => Err(format!(
                "Line {line}: 'delete' operator is refused in Typed JS subset"
            )),
            TokenKind::LBrace => Ok(JsStmt::Block(self.parse_block_stmts()?)),
            TokenKind::If => {
                self.advance();
                self.expect(&TokenKind::LParen)?;
                let cond = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                let then_branch = if self.peek_kind() == &TokenKind::LBrace {
                    self.parse_block_stmts()?
                } else if matches!(self.peek_kind(), TokenKind::Let | TokenKind::Const) {
                    let dl = self.peek().line;
                    return Err(format!(
                        "Line {dl}: Lexical declaration ('let'/'const') is forbidden in a single-statement 'if' branch without '{{ ... }}' (ECMA-262 §14.6)"
                    ));
                } else {
                    vec![self.parse_stmt()?]
                };
                let else_branch = if self.peek_kind() == &TokenKind::Else {
                    self.advance();
                    if self.peek_kind() == &TokenKind::LBrace {
                        self.parse_block_stmts()?
                    } else if matches!(self.peek_kind(), TokenKind::Let | TokenKind::Const) {
                        let dl = self.peek().line;
                        return Err(format!(
                            "Line {dl}: Lexical declaration ('let'/'const') is forbidden in a single-statement 'else' branch without '{{ ... }}' (ECMA-262 §14.6)"
                        ));
                    } else {
                        vec![self.parse_stmt()?]
                    }
                } else {
                    Vec::new()
                };
                Ok(JsStmt::If {
                    cond,
                    then_branch,
                    else_branch,
                })
            }
            TokenKind::While => {
                self.advance();
                self.expect(&TokenKind::LParen)?;
                let cond = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                let body = self.parse_block_stmts()?;
                Ok(JsStmt::While { cond, body })
            }
            TokenKind::For => {
                self.advance();
                self.expect(&TokenKind::LParen)?;
                let init = if self.peek_kind() == &TokenKind::Semi {
                    self.advance();
                    None
                } else if self.peek_kind() == &TokenKind::Let
                    || self.peek_kind() == &TokenKind::Const
                {
                    Some(Box::new(self.parse_stmt()?))
                } else {
                    let s = self.parse_assignment_no_semi()?;
                    self.expect(&TokenKind::Semi)?;
                    Some(Box::new(s))
                };
                let cond = if self.peek_kind() == &TokenKind::Semi {
                    JsExpr::Bool(true)
                } else {
                    self.parse_expr()?
                };
                self.expect(&TokenKind::Semi)?;
                let step = if self.peek_kind() == &TokenKind::RParen {
                    None
                } else {
                    Some(Box::new(self.parse_assignment_no_semi()?))
                };
                self.expect(&TokenKind::RParen)?;
                let body = self.parse_block_stmts()?;
                Ok(JsStmt::For {
                    init,
                    cond,
                    step,
                    body,
                })
            }
            TokenKind::Break => {
                self.advance();
                self.expect(&TokenKind::Semi)?;
                Ok(JsStmt::Break)
            }
            TokenKind::Continue => {
                self.advance();
                self.expect(&TokenKind::Semi)?;
                Ok(JsStmt::Continue)
            }
            TokenKind::Return => {
                let ret_line = self.advance().line;
                if self.peek_kind() == &TokenKind::Semi {
                    self.advance();
                    Ok(JsStmt::Return(None))
                } else {
                    if self.peek().line > ret_line {
                        return Err(format!(
                            "Line {ret_line}: Line terminator after 'return' is forbidden (ECMA-262 §14.10 [no LineTerminator here] ASI hazard)"
                        ));
                    }
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::Semi)?;
                    Ok(JsStmt::Return(Some(e)))
                }
            }
            _ => {
                let stmt = self.parse_assignment_or_expr_no_semi()?;
                self.expect(&TokenKind::Semi)?;
                Ok(stmt)
            }
        }
    }

    fn parse_assignment_no_semi(&mut self) -> Result<JsStmt, String> {
        let stmt = self.parse_assignment_or_expr_no_semi()?;
        match stmt {
            JsStmt::Assign { .. } | JsStmt::IndexAssign { .. } | JsStmt::MemberAssign { .. } => {
                Ok(stmt)
            }
            other => Ok(other),
        }
    }

    fn parse_assignment_or_expr_no_semi(&mut self) -> Result<JsStmt, String> {
        let line = self.peek().line;
        let lhs = self.parse_expr()?;
        if self.peek_kind() == &TokenKind::Assign {
            self.advance();
            let rhs = self.parse_expr()?;
            return match lhs {
                JsExpr::Ident(name) => Ok(JsStmt::Assign { name, value: rhs }),
                JsExpr::Index { array, index } => Ok(JsStmt::IndexAssign {
                    array: *array,
                    index: *index,
                    value: rhs,
                }),
                JsExpr::Member { object, field } => Ok(JsStmt::MemberAssign {
                    object: *object,
                    field,
                    value: rhs,
                }),
                _ => Err(format!("Line {line}: Invalid assignment target")),
            };
        }

        if let JsExpr::Call { callee, mut args } = lhs {
            if let JsExpr::Member { object, field } = *callee {
                if let JsExpr::Ident(ref obj_name) = *object {
                    if obj_name == "console" && field == "log" {
                        if args.len() != 1 {
                            return Err(format!(
                                "Line {line}: console.log expects exactly 1 argument in Typed JS subset"
                            ));
                        }
                        return Ok(JsStmt::ConsoleLog(args.remove(0)));
                    }
                }
                if field == "push" && args.len() == 1 {
                    return Ok(JsStmt::ArrayPush {
                        array: *object,
                        value: args.remove(0),
                    });
                }
                return Ok(JsStmt::ExprStmt(JsExpr::Call {
                    callee: Box::new(JsExpr::Member { object, field }),
                    args,
                }));
            }
            return Ok(JsStmt::ExprStmt(JsExpr::Call { callee, args }));
        }

        Ok(JsStmt::ExprStmt(lhs))
    }

    fn parse_expr(&mut self) -> Result<JsExpr, String> {
        self.parse_ternary()
    }

    fn parse_ternary(&mut self) -> Result<JsExpr, String> {
        let cond = self.parse_logical_or()?;
        if self.peek_kind() == &TokenKind::Question {
            self.advance();
            let then_e = self.parse_expr()?;
            self.expect(&TokenKind::Colon)?;
            let else_e = self.parse_expr()?;
            Ok(JsExpr::Ternary {
                cond: Box::new(cond),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            })
        } else {
            Ok(cond)
        }
    }

    fn parse_logical_or(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_logical_and()?;
        while self.peek_kind() == &TokenKind::OrOr {
            self.advance();
            let rhs = self.parse_logical_and()?;
            lhs = JsExpr::Binary {
                op: JsBinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_logical_and(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_bitwise_or()?;
        while self.peek_kind() == &TokenKind::AndAnd {
            self.advance();
            let rhs = self.parse_bitwise_or()?;
            lhs = JsExpr::Binary {
                op: JsBinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitwise_or(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_bitwise_xor()?;
        while self.peek_kind() == &TokenKind::Pipe {
            self.advance();
            let rhs = self.parse_bitwise_xor()?;
            lhs = JsExpr::Binary {
                op: JsBinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitwise_xor(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_bitwise_and()?;
        while self.peek_kind() == &TokenKind::Caret {
            self.advance();
            let rhs = self.parse_bitwise_and()?;
            lhs = JsExpr::Binary {
                op: JsBinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitwise_and(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_equality()?;
        while self.peek_kind() == &TokenKind::Amp {
            self.advance();
            let rhs = self.parse_equality()?;
            lhs = JsExpr::Binary {
                op: JsBinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_equality(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_relational()?;
        loop {
            let line = self.peek().line;
            let op = match self.peek_kind() {
                TokenKind::StrictEq => JsBinOp::StrictEq,
                TokenKind::StrictNe => JsBinOp::StrictNe,
                TokenKind::LooseEq | TokenKind::LooseNe => {
                    return Err(format!(
                        "Line {line}: Coercing equality ('==' / '!=') is refused; use '===' or '!=='"
                    ));
                }
                _ => break,
            };
            self.advance();
            let rhs = self.parse_relational()?;
            lhs = JsExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_relational(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_shift()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Lt => JsBinOp::Lt,
                TokenKind::Le => JsBinOp::Le,
                TokenKind::Gt => JsBinOp::Gt,
                TokenKind::Ge => JsBinOp::Ge,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_shift()?;
            lhs = JsExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_additive()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Shl => JsBinOp::Shl,
                TokenKind::Shr => JsBinOp::Shr,
                TokenKind::UShr => JsBinOp::UShr,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_additive()?;
            lhs = JsExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_additive(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_multiplicative()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => JsBinOp::Add,
                TokenKind::Minus => JsBinOp::Sub,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_multiplicative()?;
            lhs = JsExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_multiplicative(&mut self) -> Result<JsExpr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Star => JsBinOp::Mul,
                TokenKind::Slash => JsBinOp::Div,
                TokenKind::Percent => JsBinOp::Rem,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_unary()?;
            lhs = JsExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<JsExpr, String> {
        let line = self.peek().line;
        match self.peek_kind() {
            TokenKind::Minus => {
                self.advance();
                let inner = self.parse_unary()?;
                // Preserve `-0.0` and negative literals cleanly as `JsExpr::Num(-n)` when inner is literal!
                if let JsExpr::Num(n) = inner {
                    Ok(JsExpr::Num(-n))
                } else {
                    Ok(JsExpr::Unary {
                        op: JsUnOp::Neg,
                        expr: Box::new(inner),
                    })
                }
            }
            TokenKind::Bang => {
                self.advance();
                let inner = self.parse_unary()?;
                Ok(JsExpr::Unary {
                    op: JsUnOp::Not,
                    expr: Box::new(inner),
                })
            }
            TokenKind::Tilde => {
                self.advance();
                let inner = self.parse_unary()?;
                Ok(JsExpr::Unary {
                    op: JsUnOp::BitNot,
                    expr: Box::new(inner),
                })
            }
            TokenKind::Await => Err(format!(
                "Line {line}: 'await' is refused in Typed JS subset"
            )),
            TokenKind::Yield => Err(format!(
                "Line {line}: 'yield' is refused in Typed JS subset"
            )),
            TokenKind::New => Err(format!(
                "Line {line}: 'new' constructor calls are refused in Typed JS subset"
            )),
            TokenKind::Delete => Err(format!(
                "Line {line}: 'delete' is refused in Typed JS subset"
            )),
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<JsExpr, String> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek_kind() {
                TokenKind::LParen => {
                    self.advance();
                    let mut args = Vec::new();
                    while self.peek_kind() != &TokenKind::RParen {
                        args.push(self.parse_expr()?);
                        if self.peek_kind() == &TokenKind::Comma {
                            self.advance();
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                    expr = JsExpr::Call {
                        callee: Box::new(expr),
                        args,
                    };
                }
                TokenKind::LBracket => {
                    self.advance();
                    let idx = self.parse_expr()?;
                    self.expect(&TokenKind::RBracket)?;
                    expr = JsExpr::Index {
                        array: Box::new(expr),
                        index: Box::new(idx),
                    };
                }
                TokenKind::Dot => {
                    self.advance();
                    let field = self.expect_ident()?;
                    expr = JsExpr::Member {
                        object: Box::new(expr),
                        field,
                    };
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn is_arrow_closure_ahead(&self) -> bool {
        if self.peek_kind() != &TokenKind::LParen {
            return false;
        }
        // `(): T => ...` or `() => ...`
        if self.peek_n(1) == &TokenKind::RParen
            && (self.peek_n(2) == &TokenKind::Colon || self.peek_n(2) == &TokenKind::Arrow)
        {
            return true;
        }
        // `(x: T, ...)`
        matches!(self.peek_n(1), TokenKind::Ident(_)) && self.peek_n(2) == &TokenKind::Colon
    }

    fn parse_primary(&mut self) -> Result<JsExpr, String> {
        if self.is_arrow_closure_ahead() {
            let params = self.parse_param_list()?;
            let rparen_line = self.tokens[self.pos - 1].line;
            let (ret_ty, header_end_line) = if self.peek_kind() == &TokenKind::Colon {
                let colon_pos = self.pos;
                self.advance();
                let ty = self.parse_type()?;
                self.mark_erased(colon_pos, self.pos);
                (ty, self.tokens[self.pos - 1].line)
            } else {
                (JsType::Number, rparen_line)
            };
            if self.peek().line > header_end_line {
                return Err(format!(
                    "Line {header_end_line}: Line terminator before '=>' is forbidden (ECMA-262 §15.3 [no LineTerminator here])"
                ));
            }
            self.expect(&TokenKind::Arrow)?;
            let body = if self.peek_kind() == &TokenKind::LBrace {
                self.parse_block_stmts()?
            } else {
                let expr = self.parse_expr()?;
                if ret_ty == JsType::Void {
                    vec![JsStmt::ExprStmt(expr)]
                } else {
                    vec![JsStmt::Return(Some(expr))]
                }
            };
            return Ok(JsExpr::ArrowFn {
                params,
                ret_ty,
                body,
            });
        }

        let tok = self.peek().clone();
        match &tok.kind {
            TokenKind::Num(n) => {
                let v = *n;
                self.advance();
                Ok(JsExpr::Num(v))
            }
            TokenKind::True => {
                self.advance();
                Ok(JsExpr::Bool(true))
            }
            TokenKind::False => {
                self.advance();
                Ok(JsExpr::Bool(false))
            }
            TokenKind::Str(s) => {
                let v = s.clone();
                self.advance();
                Ok(JsExpr::Str(v))
            }
            TokenKind::Eval => Err(format!(
                "Line {}: 'eval' is explicitly refused in Typed JS subset",
                tok.line
            )),
            TokenKind::Ident(name) => {
                Self::check_refused_ident(tok.line, name)?;
                let id = name.clone();
                self.advance();
                Ok(JsExpr::Ident(id))
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::LBracket => {
                self.advance();
                let mut elems = Vec::new();
                while self.peek_kind() != &TokenKind::RBracket {
                    elems.push(self.parse_expr()?);
                    if self.peek_kind() == &TokenKind::Comma {
                        self.advance();
                    }
                }
                self.expect(&TokenKind::RBracket)?;
                Ok(JsExpr::ArrayLit(elems))
            }
            TokenKind::LBrace => {
                self.advance();
                let mut fields = Vec::new();
                while self.peek_kind() != &TokenKind::RBrace {
                    let fname = self.expect_ident()?;
                    self.expect(&TokenKind::Colon)?;
                    let fval = self.parse_expr()?;
                    fields.push((fname, fval));
                    if self.peek_kind() == &TokenKind::Comma {
                        self.advance();
                    }
                }
                self.expect(&TokenKind::RBrace)?;
                Ok(JsExpr::RecordLit(fields))
            }
            _ => Err(format!(
                "Line {}: Unexpected token '{}' in expression",
                tok.line, tok.lexeme
            )),
        }
    }
}
