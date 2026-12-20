//! Typed JavaScript subset surface AST definitions.

/// Static types in the supported Typed JavaScript subset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsType {
    /// IEEE-754 double (`number`).
    Number,
    /// Boolean (`boolean`).
    Boolean,
    /// UTF-8/UTF-16 string (`string`).
    String,
    /// Void return (`void`).
    Void,
    /// Homogeneous array (`Array<T>`).
    Array(Box<JsType>),
    /// Named or structural record (`{ f1: T1, ... }`).
    Record {
        /// Optional alias name (`Point`, `Box2D`, ...).
        name: Option<String>,
        /// Ordered `(field_name, field_type)` list.
        fields: Vec<(String, JsType)>,
    },
    /// First-class function/closure type `(T1, T2, ...) => R`.
    Function {
        /// Parameter types.
        params: Vec<JsType>,
        /// Return type.
        ret: Box<JsType>,
    },
}

/// Top-level `type Alias = { ... };` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAlias {
    /// Alias identifier.
    pub name: String,
    /// Underlying type.
    pub ty: JsType,
}

/// Unary operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JsUnOp {
    /// Arithmetic negation (`-x`).
    Neg,
    /// Logical negation (`!b`).
    Not,
    /// 32-bit bitwise complement (`~x`).
    BitNot,
}

/// Binary operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JsBinOp {
    /// `+` (numeric addition or string concatenation, resolved by typechecker).
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `%`
    Rem,
    /// `===`
    StrictEq,
    /// `!==`
    StrictNe,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `&&`
    And,
    /// `||`
    Or,
    /// `&`
    BitAnd,
    /// `|`
    BitOr,
    /// `^`
    BitXor,
    /// `<<`
    Shl,
    /// `>>`
    Shr,
    /// `>>>`
    UShr,
}

/// Surface expressions.
#[derive(Debug, Clone, PartialEq)]
pub enum JsExpr {
    /// Numeric literal.
    Num(f64),
    /// Boolean literal.
    Bool(bool),
    /// String literal.
    Str(String),
    /// Identifier reference.
    Ident(String),
    /// Unary operation.
    Unary {
        /// Operator.
        op: JsUnOp,
        /// Operand.
        expr: Box<JsExpr>,
    },
    /// Binary operation.
    Binary {
        /// Operator.
        op: JsBinOp,
        /// Left operand.
        lhs: Box<JsExpr>,
        /// Right operand.
        rhs: Box<JsExpr>,
    },
    /// Conditional expression `cond ? then_e : else_e`.
    Ternary {
        /// Condition.
        cond: Box<JsExpr>,
        /// True branch.
        then_e: Box<JsExpr>,
        /// False branch.
        else_e: Box<JsExpr>,
    },
    /// Function or closure call `callee(args...)`.
    Call {
        /// Callee expression.
        callee: Box<JsExpr>,
        /// Arguments.
        args: Vec<JsExpr>,
    },
    /// Array literal `[e1, e2, ...]`.
    ArrayLit(Vec<JsExpr>),
    /// Record literal `{ f1: e1, f2: e2, ... }`.
    RecordLit(Vec<(String, JsExpr)>),
    /// Array indexing `array[index]`.
    Index {
        /// Array expression.
        array: Box<JsExpr>,
        /// Index expression.
        index: Box<JsExpr>,
    },
    /// Property access `object.field` (including `.length`).
    Member {
        /// Receiver expression.
        object: Box<JsExpr>,
        /// Property name.
        field: String,
    },
    /// Arrow closure `(p1: T1, ...): R => body`.
    ArrowFn {
        /// Typed parameters.
        params: Vec<(String, JsType)>,
        /// Declared return type.
        ret_ty: JsType,
        /// Closure body statements.
        body: Vec<JsStmt>,
    },
}

/// Surface statements.
#[derive(Debug, Clone, PartialEq)]
pub enum JsStmt {
    /// `let x: T = init;` or `const x: T = init;`.
    VarDecl {
        /// Variable identifier.
        name: String,
        /// Mutable (`let`) vs immutable (`const`).
        mutable: bool,
        /// Declared or inferred static type.
        ty: Option<JsType>,
        /// Initializer expression.
        init: JsExpr,
    },
    /// Variable assignment `name = value;`.
    Assign {
        /// Target variable.
        name: String,
        /// RHS value.
        value: JsExpr,
    },
    /// Array element assignment `array[index] = value;`.
    IndexAssign {
        /// Target array expression.
        array: JsExpr,
        /// Index expression.
        index: JsExpr,
        /// RHS value.
        value: JsExpr,
    },
    /// Record field assignment `object.field = value;`.
    MemberAssign {
        /// Target record expression.
        object: JsExpr,
        /// Field name.
        field: String,
        /// RHS value.
        value: JsExpr,
    },
    /// `array.push(value);` statement.
    ArrayPush {
        /// Target array expression.
        array: JsExpr,
        /// Element to append.
        value: JsExpr,
    },
    /// `console.log(expr);` host trace statement.
    ConsoleLog(JsExpr),
    /// Standalone expression statement `f(x);`.
    ExprStmt(JsExpr),
    /// Block `{ stmts... }`.
    Block(Vec<JsStmt>),
    /// `if (cond) { then_branch } else { else_branch }`.
    If {
        /// Boolean condition.
        cond: JsExpr,
        /// Then statements.
        then_branch: Vec<JsStmt>,
        /// Else statements.
        else_branch: Vec<JsStmt>,
    },
    /// `while (cond) { body }`.
    While {
        /// Loop condition.
        cond: JsExpr,
        /// Loop body.
        body: Vec<JsStmt>,
    },
    /// `for (init; cond; step) { body }`.
    For {
        /// Optional init statement (`let i: number = 0`).
        init: Option<Box<JsStmt>>,
        /// Loop condition.
        cond: JsExpr,
        /// Optional step statement (`i = i + 1`).
        step: Option<Box<JsStmt>>,
        /// Loop body.
        body: Vec<JsStmt>,
    },
    /// `break;`.
    Break,
    /// `continue;`.
    Continue,
    /// `return expr;`.
    Return(Option<JsExpr>),
}

/// Top-level named function definition.
#[derive(Debug, Clone, PartialEq)]
pub struct JsFunction {
    /// Function identifier.
    pub name: String,
    /// Typed parameter list.
    pub params: Vec<(String, JsType)>,
    /// Return type.
    pub ret_ty: JsType,
    /// Function body statements.
    pub body: Vec<JsStmt>,
}

/// Complete Typed JavaScript program.
#[derive(Debug, Clone, PartialEq)]
pub struct JsProgram {
    /// Record type aliases (`type Point = ...`).
    pub type_aliases: Vec<TypeAlias>,
    /// Top-level functions (must include `main`).
    pub functions: Vec<JsFunction>,
}
