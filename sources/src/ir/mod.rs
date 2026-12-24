//! Structured `JS-MIR` intermediate representation, ECMA-262 numeric/bitwise semantics,
//! and Rattle 6-state process execution snapshots.

pub mod heap;
pub mod interp;
pub mod lower;

pub use heap::{GcStats, Heap, HeapObj, RuntimeVal};
pub use interp::{
    interpret_mir, non_vacuous_progress, rattle_refines, EvalConfig, ExecSnapshot, ExecStatus,
    SplitMix64,
};
pub use lower::lower_to_mir;

/// Static types in Structured `JS-MIR`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirType {
    /// IEEE-754 binary64 (`f64`).
    Num,
    /// Boolean (`bool`).
    Bool,
    /// Immutable string (`String`).
    Str,
    /// Unit / void (`()`).
    Unit,
    /// Homogeneous heap array (`Array<T>`).
    Array(Box<MirType>),
    /// Named heap record (`struct Rec_<Name>`).
    Record(String),
    /// First-class closure `(params) -> ret`.
    Closure {
        /// Parameter types (excluding the hidden `__env` parameter).
        params: Vec<MirType>,
        /// Return type.
        ret: Box<MirType>,
    },
}

/// Unary operators in `JS-MIR`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    /// IEEE-754 negation (`-x`).
    Neg,
    /// Boolean negation (`!b`).
    Not,
    /// ECMA-262 32-bit bitwise NOT (`~ToInt32(x)` widened to `f64`).
    BitNot,
}

/// Binary operators in `JS-MIR` (disambiguated by static type during lowering).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    /// `f64 + f64`
    Add,
    /// `f64 - f64`
    Sub,
    /// `f64 * f64`
    Mul,
    /// `f64 / f64`
    Div,
    /// `f64 % f64` (IEEE-754 `fmod` remainder)
    Rem,
    /// Strict equality `===`
    Eq,
    /// Strict inequality `!==`
    Ne,
    /// `f64 < f64`
    Lt,
    /// `f64 <= f64`
    Le,
    /// `f64 > f64`
    Gt,
    /// `f64 >= f64`
    Ge,
    /// Short-circuit boolean `&&`
    And,
    /// Short-circuit boolean `||`
    Or,
    /// `ToInt32(a) & ToInt32(b)` -> `f64`
    BitAnd,
    /// `ToInt32(a) | ToInt32(b)` -> `f64`
    BitOr,
    /// `ToInt32(a) ^ ToInt32(b)` -> `f64`
    BitXor,
    /// `ToInt32(a) << (ToUint32(b) & 31)` -> `f64`
    Shl,
    /// `ToInt32(a) >> (ToUint32(b) & 31)` -> `f64`
    ShrSigned,
    /// `(ToUint32(a) >> (ToUint32(b) & 31))` -> `f64`
    ShrUnsigned,
    /// `string + string`
    StrConcat,
}

/// Structured `JS-MIR` expressions.
///
/// Note: `PartialEq` / `Eq` uses IEEE-754 observational bit equality on `NumLit`
/// (`(a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits()`), distinguishing `-0.0` from `+0.0`
/// while remaining reflexive on `NaN`!
#[derive(Debug, Clone)]
pub enum MirExpr {
    /// `f64` literal (preserving `-0.0` sign bit).
    NumLit(f64),
    /// Boolean literal.
    BoolLit(bool),
    /// String literal.
    StrLit(String),
    /// Unit value `()`.
    UnitLit,
    /// Local variable reference.
    Var(String),
    /// Unary operation.
    Unary {
        /// Operator.
        op: UnOp,
        /// Operand.
        expr: Box<MirExpr>,
    },
    /// Binary operation.
    Binary {
        /// Operator.
        op: BinOp,
        /// Left operand.
        lhs: Box<MirExpr>,
        /// Right operand.
        rhs: Box<MirExpr>,
    },
    /// Conditional expression `cond ? then_e : else_e`.
    Ternary {
        /// Boolean condition.
        cond: Box<MirExpr>,
        /// True branch.
        then_e: Box<MirExpr>,
        /// False branch.
        else_e: Box<MirExpr>,
    },
    /// Direct call to a closed top-level `MirFunction`.
    Call {
        /// Callee function name.
        callee: String,
        /// Arguments.
        args: Vec<MirExpr>,
    },
    /// Allocate closure bundling `func_name` and heap capture record `env_record`.
    MakeClosure {
        /// Lifted top-level function name.
        func_name: String,
        /// Generated capture record struct name.
        env_record: String,
        /// Captured `(field_name, value)` pairs.
        captures: Vec<(String, MirExpr)>,
        /// Public parameter types of the closure.
        param_types: Vec<MirType>,
        /// Return type of the closure.
        ret_type: MirType,
    },
    /// Indirect call through a closure value.
    CallClosure {
        /// Closure expression.
        closure: Box<MirExpr>,
        /// Arguments.
        args: Vec<MirExpr>,
        /// Expected return type.
        ret_type: MirType,
    },
    /// Allocate homogeneous heap array `[e1, e2, ...]`.
    AllocArray {
        /// Element type.
        elem_ty: MirType,
        /// Initial elements.
        elems: Vec<MirExpr>,
    },
    /// Bounds-checked array read `array[index]`.
    ArrayGet {
        /// Array expression.
        array: Box<MirExpr>,
        /// Numeric index expression.
        index: Box<MirExpr>,
        /// Element type.
        elem_ty: MirType,
    },
    /// Array length `array.length` (returns `f64`).
    ArrayLen {
        /// Array expression.
        array: Box<MirExpr>,
    },
    /// String length `str.length` (returns `f64`).
    StrLen {
        /// String expression.
        str_expr: Box<MirExpr>,
    },
    /// Allocate named heap record `Rec_<name> { fields... }`.
    AllocRecord {
        /// Record struct name.
        record_name: String,
        /// Ordered `(field_name, value)` initializers.
        fields: Vec<(String, MirExpr)>,
    },
    /// Read field from heap record.
    RecordGet {
        /// Record expression.
        record: Box<MirExpr>,
        /// Record struct name.
        record_name: String,
        /// Field name.
        field: String,
        /// Field static type.
        field_ty: MirType,
    },
}

impl PartialEq for MirExpr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::NumLit(a), Self::NumLit(b)) => {
                (a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits()
            }
            (Self::BoolLit(a), Self::BoolLit(b)) => a == b,
            (Self::StrLit(a), Self::StrLit(b)) => a == b,
            (Self::UnitLit, Self::UnitLit) => true,
            (Self::Var(a), Self::Var(b)) => a == b,
            (Self::Unary { op: oa, expr: ea }, Self::Unary { op: ob, expr: eb }) => {
                oa == ob && ea == eb
            }
            (
                Self::Binary {
                    op: oa,
                    lhs: la,
                    rhs: ra,
                },
                Self::Binary {
                    op: ob,
                    lhs: lb,
                    rhs: rb,
                },
            ) => oa == ob && la == lb && ra == rb,
            (
                Self::Ternary {
                    cond: ca,
                    then_e: ta,
                    else_e: ea,
                },
                Self::Ternary {
                    cond: cb,
                    then_e: tb,
                    else_e: eb,
                },
            ) => ca == cb && ta == tb && ea == eb,
            (
                Self::Call {
                    callee: ca,
                    args: aa,
                },
                Self::Call {
                    callee: cb,
                    args: ab,
                },
            ) => ca == cb && aa == ab,
            (
                Self::MakeClosure {
                    func_name: fa,
                    env_record: era,
                    captures: ca,
                    param_types: pa,
                    ret_type: ra,
                },
                Self::MakeClosure {
                    func_name: fb,
                    env_record: erb,
                    captures: cb,
                    param_types: pb,
                    ret_type: rb,
                },
            ) => fa == fb && era == erb && ca == cb && pa == pb && ra == rb,
            (
                Self::CallClosure {
                    closure: ca,
                    args: aa,
                    ret_type: ra,
                },
                Self::CallClosure {
                    closure: cb,
                    args: ab,
                    ret_type: rb,
                },
            ) => ca == cb && aa == ab && ra == rb,
            (
                Self::AllocArray {
                    elem_ty: ta,
                    elems: ea,
                },
                Self::AllocArray {
                    elem_ty: tb,
                    elems: eb,
                },
            ) => ta == tb && ea == eb,
            (
                Self::ArrayGet {
                    array: aa,
                    index: ia,
                    elem_ty: ta,
                },
                Self::ArrayGet {
                    array: ab,
                    index: ib,
                    elem_ty: tb,
                },
            ) => aa == ab && ia == ib && ta == tb,
            (Self::ArrayLen { array: aa }, Self::ArrayLen { array: ab }) => aa == ab,
            (Self::StrLen { str_expr: sa }, Self::StrLen { str_expr: sb }) => sa == sb,
            (
                Self::AllocRecord {
                    record_name: na,
                    fields: fa,
                },
                Self::AllocRecord {
                    record_name: nb,
                    fields: fb,
                },
            ) => na == nb && fa == fb,
            (
                Self::RecordGet {
                    record: ra,
                    record_name: na,
                    field: fa,
                    field_ty: ta,
                },
                Self::RecordGet {
                    record: rb,
                    record_name: nb,
                    field: fb,
                    field_ty: tb,
                },
            ) => ra == rb && na == nb && fa == fb && ta == tb,
            _ => false,
        }
    }
}

impl Eq for MirExpr {}

/// Structured `JS-MIR` statements (no unstructured basic blocks or gotos).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStmt {
    /// No-op.
    Skip,
    /// Typed local variable declaration `let name: ty = init;`.
    Let {
        /// Alpha-unique local variable name.
        name: String,
        /// Static type.
        ty: MirType,
        /// Initializer.
        init: MirExpr,
    },
    /// Local variable assignment `name = value;`.
    Assign {
        /// Target variable name.
        name: String,
        /// New value.
        value: MirExpr,
    },
    /// Bounds-checked array write `array[index] = value;`.
    ArraySet {
        /// Array expression.
        array: MirExpr,
        /// Index expression.
        index: MirExpr,
        /// Element value.
        value: MirExpr,
    },
    /// Append element `array.push(value);`.
    ArrayPush {
        /// Array expression.
        array: MirExpr,
        /// Element value.
        value: MirExpr,
    },
    /// Mutate heap record field `record.field = value;`.
    RecordSet {
        /// Record expression.
        record: MirExpr,
        /// Record struct name.
        record_name: String,
        /// Field name.
        field: String,
        /// New value.
        value: MirExpr,
    },
    /// Host observable output `console.log(expr)` (recorded in `.verdict.axioms`).
    Print {
        /// Expression to print.
        expr: MirExpr,
        /// Static type of `expr` (`Num`, `Bool`, or `Str`).
        ty: MirType,
    },
    /// Evaluate expression for side effects.
    ExprStmt(MirExpr),
    /// Sequential composition `s1; s2`.
    Seq(Box<MirStmt>, Box<MirStmt>),
    /// Structured conditional `if (cond) { then_s } else { else_s }`.
    If {
        /// Boolean condition.
        cond: MirExpr,
        /// True branch.
        then_s: Box<MirStmt>,
        /// False branch.
        else_s: Box<MirStmt>,
    },
    /// Structured loop `for (; cond; step) { body }` (preserving `step` on `continue`!).
    While {
        /// Boolean loop condition.
        cond: MirExpr,
        /// Optional `for`-loop increment executed after body AND on `continue`.
        step: Option<Box<MirStmt>>,
        /// Loop body.
        body: Box<MirStmt>,
    },
    /// Exit innermost enclosing `While`.
    Break,
    /// Advance to `step` and next iteration of innermost enclosing `While`.
    Continue,
    /// Return from current function.
    Return(MirExpr),
}

/// Record struct schema in `JS-MIR`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordDef {
    /// Unique record name.
    pub name: String,
    /// Ordered `(field_name, field_type)` pairs.
    pub fields: Vec<(String, MirType)>,
}

/// Closed top-level function in `JS-MIR`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFunction {
    /// Unique function name.
    pub name: String,
    /// Typed parameters.
    pub params: Vec<(String, MirType)>,
    /// Return type.
    pub ret_ty: MirType,
    /// Structured body statement.
    pub body: MirStmt,
}

/// Complete lowered `JS-MIR` program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirProgram {
    /// All user records, mutable capture cells, and closure environment structs.
    pub records: Vec<RecordDef>,
    /// All top-level and closure-lifted functions.
    pub functions: Vec<MirFunction>,
    /// Declared host FFI axioms (e.g., `"host.console.log"`).
    pub required_axioms: Vec<String>,
}

/// Exact ECMA-262 §7.1.7 `ToUint32(x)` conversion (zero C/C++ float-to-int UB).
pub fn js_to_uint32(x: f64) -> u32 {
    if !x.is_finite() || x == 0.0 {
        return 0;
    }
    let mut r = x.trunc() % 4_294_967_296.0;
    if r < 0.0 {
        r += 4_294_967_296.0;
    }
    r as u32
}

/// Exact ECMA-262 §7.1.6 `ToInt32(x)` conversion.
pub fn js_to_int32(x: f64) -> i32 {
    js_to_uint32(x) as i32
}

/// Exact ECMA-262 §6.1.6.1.20 `Number::toString(x, 10)` formatting across the entire IEEE-754
/// `f64` domain (`+0.0` and `-0.0` -> `"0"`, `NaN` -> `"NaN"`, `±Inf` -> `"±Infinity"`, fixed
/// decimal for `-6 < n <= 21`, and lowercase `'e±'` scientific notation without leading exponent
/// zeros for `n <= -6` or `n > 21`).
pub fn fmt_js_num(n: f64) -> String {
    if n.is_nan() {
        return "NaN".to_string();
    }
    if n.is_infinite() {
        return if n.is_sign_positive() {
            "Infinity".to_string()
        } else {
            "-Infinity".to_string()
        };
    }
    if n == 0.0 {
        return "0".to_string();
    }
    let neg = n.is_sign_negative();
    let abs_n = n.abs();
    let sci = format!("{abs_n:e}");
    let (mant, exp_s) = sci.split_once('e').unwrap_or((sci.as_str(), "0"));
    let exp: i32 = exp_s.parse().unwrap_or(0);
    let (mut digits, mut dec_exp): (String, i32) =
        if let Some((int_p, frac_p)) = mant.split_once('.') {
            (
                format!("{int_p}{frac_p}"),
                exp - i32::try_from(frac_p.len()).unwrap_or(0),
            )
        } else {
            (mant.to_string(), exp)
        };
    while digits.len() > 1 && digits.starts_with('0') {
        digits.remove(0);
    }
    while digits.len() > 1 && digits.ends_with('0') {
        digits.pop();
        dec_exp += 1;
    }
    let k = i32::try_from(digits.len()).unwrap_or(1);
    let n_pos = dec_exp + k;
    let body = if k <= n_pos && n_pos <= 21 {
        let zeros = "0".repeat(usize::try_from(n_pos - k).unwrap_or(0));
        format!("{digits}{zeros}")
    } else if 0 < n_pos && n_pos <= 21 {
        let split_at = usize::try_from(n_pos).unwrap_or(1);
        format!("{}.{}", &digits[..split_at], &digits[split_at..])
    } else if -6 < n_pos && n_pos <= 0 {
        let zeros = "0".repeat(usize::try_from(-n_pos).unwrap_or(0));
        format!("0.{zeros}{digits}")
    } else {
        let sci_e = n_pos - 1;
        let sign_ch = if sci_e >= 0 { '+' } else { '-' };
        let abs_e = sci_e.unsigned_abs();
        if digits.len() == 1 {
            format!("{digits}e{sign_ch}{abs_e}")
        } else {
            format!("{}.{}e{sign_ch}{abs_e}", &digits[..1], &digits[1..])
        }
    };
    if neg {
        format!("-{body}")
    } else {
        body
    }
}
