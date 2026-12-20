//! Typed JavaScript subset frontend: lexer, recursive-descent parser, static typechecker,
//! subset restriction gate, and token-accurate TypeScript annotation stripper for Node.js.

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod typecheck;

pub use ast::{JsBinOp, JsExpr, JsFunction, JsProgram, JsStmt, JsType, JsUnOp, TypeAlias};
pub use lexer::{strip_types_for_node, tokenize, Token, TokenKind};
pub use parser::parse_program;
pub use typecheck::typecheck_program;
