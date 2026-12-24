//! Seeded `SplitMix64` reference operational interpreter for Structured `JS-MIR`
//! implementing Rattle's 6-state `ExecStatus`, `IsCompiledFrom` (`rattle_refines`),
//! `NonVacuousProgress`, and periodic GC isomorphism verification.

use std::collections::{BTreeMap, HashMap};

use crate::ir::heap::{verify_gc_isomorphism, Heap, HeapObj, RuntimeVal};
use crate::ir::{
    fmt_js_num, js_to_int32, js_to_uint32, BinOp, MirExpr, MirFunction, MirProgram, MirStmt, UnOp,
};

///Deterministic `SplitMix64` PRNG (matching Rattle `compiler/interpreter` & `x86-model`)
/// used to jitter monotonic `BlockId` strides so observable program behavior is proved
/// invariant under allocator address choices.
#[derive(Debug, Clone)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    /// Construct a `SplitMix64` generator from `seed`.
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Generate the next 64-bit pseudorandom word.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Generate a positive `BlockId` allocation stride in `1..=8`.
    pub fn next_stride(&mut self) -> u64 {
        (self.next_u64() % 8) + 1
    }
}

/// Rattle `Behavior.antt` 6-state process execution status lattice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecStatus {
    /// Still executing.
    Running,
    /// Deadlocked (unreachable in single-threaded `JS-MIR`).
    Deadlocked,
    /// Deterministic runtime trap (e.g. array OOB, negative/non-int index; exit code 101).
    Panicked(String),
    /// Step or call-stack fuel exhausted (exit code 102).
    Overflowed(String),
    /// Clean exit with process exit code (`0` on normal `main()` completion).
    Exited(i32),
    /// Specification fault / UB (must NEVER occur on well-typed `JS-MIR`).
    Crashed(String),
}

/// Observable execution snapshot compared across `JS-MIR`, `Node.js`, `Clang++`, and `.NET 9`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecSnapshot {
    /// Final 6-state status.
    pub status: ExecStatus,
    /// Formatted return value of `main()` when `status == Exited(0)`.
    pub return_val: Option<String>,
    /// Ordered `console.log(...)` stdout lines.
    pub stdout_lines: Vec<String>,
    /// Number of statement/expression steps executed in the interpreter.
    pub steps_taken: u64,
    /// Number of verified GC cycles performed.
    pub gc_collections: u64,
    /// True if every GC cycle passed `verify_gc_isomorphism`.
    pub gc_isomorphism_verified: bool,
}

/// Interpreter resource and nondeterminism configuration.
#[derive(Debug, Clone, Copy)]
pub struct EvalConfig {
    /// `SplitMix64` seed controlling monotonic `BlockId` base & strides.
    pub seed: u64,
    /// Maximum evaluation steps before `ExecStatus::Overflowed`.
    pub max_steps: u64,
    /// Maximum call-stack depth before `ExecStatus::Overflowed`.
    pub max_call_depth: usize,
    /// Trigger mark-sweep GC + isomorphism verification every `N` allocations (`0` disables).
    pub gc_stress_interval: u64,
}

impl Default for EvalConfig {
    fn default() -> Self {
        Self {
            seed: 0xC0FF_EE20_2612_2001,
            max_steps: 500_000,
            max_call_depth: 256,
            gc_stress_interval: 16,
        }
    }
}

/// Rattle `IsCompiledFrom` / `Explains` behavioral refinement check:
/// - If `spec.status` is `Crashed`, any target refines it;
/// - If `tgt.status` is `Overflowed`, `tgt.stdout_lines` must be a prefix of `spec.stdout_lines`;
/// - If both `Panicked`, both trapped deterministically and `tgt.stdout_lines == spec.stdout_lines`;
/// - Otherwise status, `return_val`, and `stdout_lines` must match identically.
pub fn rattle_refines(spec: &ExecSnapshot, tgt: &ExecSnapshot) -> bool {
    if matches!(spec.status, ExecStatus::Crashed(_)) {
        return true;
    }
    if matches!(tgt.status, ExecStatus::Overflowed(_)) {
        return tgt.stdout_lines.len() <= spec.stdout_lines.len()
            && spec.stdout_lines[..tgt.stdout_lines.len()] == tgt.stdout_lines[..];
    }
    if matches!(spec.status, ExecStatus::Panicked(_))
        && matches!(tgt.status, ExecStatus::Panicked(_))
    {
        return spec.return_val.is_none()
            && tgt.return_val.is_none()
            && spec.stdout_lines == tgt.stdout_lines;
    }
    spec.status == tgt.status
        && spec.return_val == tgt.return_val
        && spec.stdout_lines == tgt.stdout_lines
}

/// Closes Rattle's resource-exhaustion vacuity loophole (`THREAT_MODEL_DETAILS.md`):
/// requires that `tgt` actually completed cleanly (`Exited(0)` with a return value, or
/// deterministic `Panicked` trap without a return value — rejecting `Overflowed`, `Crashed`,
/// `Running`, `Deadlocked`, and malformed exit statuses).
pub fn non_vacuous_progress(tgt: &ExecSnapshot) -> bool {
    match tgt.status {
        ExecStatus::Exited(0) => tgt.return_val.is_some(),
        ExecStatus::Panicked(_) => tgt.return_val.is_none(),
        ExecStatus::Exited(_)
        | ExecStatus::Overflowed(_)
        | ExecStatus::Crashed(_)
        | ExecStatus::Running
        | ExecStatus::Deadlocked => false,
    }
}

enum FlowSignal {
    Next,
    Break,
    Continue,
    Return(RuntimeVal),
}

enum InterpFault {
    Panic(String),
    Overflow(String),
    Crash(String),
}

/// Execute `prog`'s `main` function under `cfg` and return its observable `ExecSnapshot`.
pub fn interpret_mir(prog: &MirProgram, cfg: EvalConfig) -> ExecSnapshot {
    let mut rng = SplitMix64::new(cfg.seed);
    let init_id = (rng.next_u64() % 64) + 1;
    let mut vm = Vm {
        fn_map: prog.functions.iter().map(|f| (f.name.clone(), f)).collect(),
        heap: Heap::new(init_id),
        frames: Vec::new(),
        shadow_roots: Vec::new(),
        raw_stdout: String::new(),
        rng,
        cfg,
        steps: 0,
        allocs: 0,
        gc_collections: 0,
        gc_iso_ok: true,
    };

    let collect_lines = |s: &str| -> Vec<String> {
        if s.is_empty() {
            Vec::new()
        } else {
            s.strip_suffix('\n')
                .unwrap_or(s)
                .split('\n')
                .map(str::to_string)
                .collect()
        }
    };

    match vm.call_named("main", Vec::new()) {
        Ok(ret_val) => ExecSnapshot {
            status: ExecStatus::Exited(0),
            return_val: Some(vm.format_return_val(&ret_val)),
            stdout_lines: collect_lines(&vm.raw_stdout),
            steps_taken: vm.steps,
            gc_collections: vm.gc_collections,
            gc_isomorphism_verified: vm.gc_iso_ok,
        },
        Err(InterpFault::Panic(msg)) => ExecSnapshot {
            status: ExecStatus::Panicked(msg),
            return_val: None,
            stdout_lines: collect_lines(&vm.raw_stdout),
            steps_taken: vm.steps,
            gc_collections: vm.gc_collections,
            gc_isomorphism_verified: vm.gc_iso_ok,
        },
        Err(InterpFault::Overflow(msg)) => ExecSnapshot {
            status: ExecStatus::Overflowed(msg),
            return_val: None,
            stdout_lines: collect_lines(&vm.raw_stdout),
            steps_taken: vm.steps,
            gc_collections: vm.gc_collections,
            gc_isomorphism_verified: vm.gc_iso_ok,
        },
        Err(InterpFault::Crash(msg)) => ExecSnapshot {
            status: ExecStatus::Crashed(msg),
            return_val: None,
            stdout_lines: collect_lines(&vm.raw_stdout),
            steps_taken: vm.steps,
            gc_collections: vm.gc_collections,
            gc_isomorphism_verified: vm.gc_iso_ok,
        },
    }
}

struct Vm<'a> {
    fn_map: HashMap<String, &'a MirFunction>,
    heap: Heap,
    frames: Vec<HashMap<String, RuntimeVal>>,
    shadow_roots: Vec<u64>,
    raw_stdout: String,
    rng: SplitMix64,
    cfg: EvalConfig,
    steps: u64,
    allocs: u64,
    gc_collections: u64,
    gc_iso_ok: bool,
}

impl<'a> Vm<'a> {
    fn pin_temp(&mut self, val: &RuntimeVal) {
        if let RuntimeVal::Ptr(id) = val {
            self.shadow_roots.push(*id);
        }
    }

    fn tick(&mut self) -> Result<(), InterpFault> {
        self.steps += 1;
        if self.steps > self.cfg.max_steps {
            Err(InterpFault::Overflow("Step budget exhausted".to_string()))
        } else {
            Ok(())
        }
    }

    fn alloc_obj(&mut self, obj: HeapObj, extra_roots: &[u64]) -> Result<u64, InterpFault> {
        let stride = self.rng.next_stride();
        let id = self
            .heap
            .try_alloc_with_stride(obj, stride)
            .ok_or_else(|| InterpFault::Overflow("Heap BlockId space exhausted".to_string()))?;
        self.allocs += 1;
        if self.cfg.gc_stress_interval > 0
            && self.allocs.is_multiple_of(self.cfg.gc_stress_interval)
        {
            let mut roots = self.collect_stack_roots();
            roots.extend_from_slice(extra_roots);
            roots.push(id);
            let snapshot_before = self.heap.clone();
            let _stats = self.heap.collect_garbage(&roots);
            self.gc_collections += 1;
            if let Err(err) = verify_gc_isomorphism(&snapshot_before, &self.heap, &roots, &roots) {
                self.gc_iso_ok = false;
                return Err(InterpFault::Crash(format!(
                    "GC isomorphism violated: {err}"
                )));
            }
        }
        Ok(id)
    }

    fn collect_stack_roots(&self) -> Vec<u64> {
        let mut roots = self.shadow_roots.clone();
        for frame in &self.frames {
            for v in frame.values() {
                if let RuntimeVal::Ptr(id) = v {
                    roots.push(*id);
                }
            }
        }
        roots
    }

    fn format_val(&self, v: &RuntimeVal) -> String {
        match v {
            RuntimeVal::Num(n) => fmt_js_num(*n),
            RuntimeVal::Bool(b) => b.to_string(),
            RuntimeVal::Str(s) => s.clone(),
            RuntimeVal::Unit => "undefined".to_string(),
            RuntimeVal::Ptr(id) => format!("<heap#{id}>"),
        }
    }

    fn format_return_val(&self, v: &RuntimeVal) -> String {
        match v {
            RuntimeVal::Num(n) if *n == 0.0 && n.is_sign_negative() => "-0".to_string(),
            _ => self.format_val(v),
        }
    }

    fn call_named(&mut self, name: &str, args: Vec<RuntimeVal>) -> Result<RuntimeVal, InterpFault> {
        if self.frames.len() >= self.cfg.max_call_depth {
            return Err(InterpFault::Overflow(format!(
                "Call stack depth limit ({}) exceeded in '{name}'",
                self.cfg.max_call_depth
            )));
        }
        let func = *self
            .fn_map
            .get(name)
            .ok_or_else(|| InterpFault::Crash(format!("Missing MIR function '{name}'")))?;
        if func.params.len() != args.len() {
            return Err(InterpFault::Crash(format!(
                "Arity mismatch calling '{name}'"
            )));
        }
        let mut frame = HashMap::new();
        for ((pname, _), aval) in func.params.iter().zip(args) {
            frame.insert(pname.clone(), aval);
        }
        self.frames.push(frame);
        let sig = self.exec_stmt(&func.body);
        self.frames.pop();
        match sig? {
            FlowSignal::Return(v) => Ok(v),
            FlowSignal::Next => Ok(RuntimeVal::Unit),
            FlowSignal::Break | FlowSignal::Continue => {
                Err(InterpFault::Crash("Unenclosed break/continue".to_string()))
            }
        }
    }

    fn exec_stmt(&mut self, stmt: &MirStmt) -> Result<FlowSignal, InterpFault> {
        self.tick()?;
        match stmt {
            MirStmt::Skip => Ok(FlowSignal::Next),
            MirStmt::Let { name, init, .. } => {
                let v = self.eval_expr(init)?;
                self.frames.last_mut().unwrap().insert(name.clone(), v);
                Ok(FlowSignal::Next)
            }
            MirStmt::Assign { name, value } => {
                let v = self.eval_expr(value)?;
                let frame = self.frames.last_mut().unwrap();
                if !frame.contains_key(name) {
                    return Err(InterpFault::Crash(format!(
                        "Assign to undeclared MIR local '{name}'"
                    )));
                }
                frame.insert(name.clone(), v);
                Ok(FlowSignal::Next)
            }
            MirStmt::ArraySet {
                array,
                index,
                value,
            } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let arr_v = self.eval_expr(array)?;
                    self.pin_temp(&arr_v);
                    let idx_v = self.eval_expr(index)?;
                    self.pin_temp(&idx_v);
                    let val_v = self.eval_expr(value)?;
                    let ptr = Self::expect_ptr(&arr_v)?;
                    match self.heap.get_mut(ptr) {
                        Some(HeapObj::Array(elems)) => {
                            let idx = Self::checked_index_in_bounds(&idx_v, elems.len())?;
                            elems[idx] = val_v;
                            Ok(FlowSignal::Next)
                        }
                        _ => Err(InterpFault::Crash("Invalid array BlockId".to_string())),
                    }
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirStmt::ArrayPush { array, value } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let arr_v = self.eval_expr(array)?;
                    self.pin_temp(&arr_v);
                    let val_v = self.eval_expr(value)?;
                    let ptr = Self::expect_ptr(&arr_v)?;
                    match self.heap.get_mut(ptr) {
                        Some(HeapObj::Array(elems)) => {
                            elems.push(val_v);
                            Ok(FlowSignal::Next)
                        }
                        _ => Err(InterpFault::Crash("Invalid array BlockId".to_string())),
                    }
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirStmt::RecordSet {
                record,
                field,
                value,
                ..
            } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let rec_v = self.eval_expr(record)?;
                    self.pin_temp(&rec_v);
                    let val_v = self.eval_expr(value)?;
                    let ptr = Self::expect_ptr(&rec_v)?;
                    match self.heap.get_mut(ptr) {
                        Some(HeapObj::Record { fields, .. }) => {
                            fields.insert(field.clone(), val_v);
                            Ok(FlowSignal::Next)
                        }
                        _ => Err(InterpFault::Crash("Invalid record BlockId".to_string())),
                    }
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirStmt::Print { expr, .. } => {
                let v = self.eval_expr(expr)?;
                let formatted = self.format_val(&v);
                self.raw_stdout.push_str(&formatted);
                self.raw_stdout.push('\n');
                Ok(FlowSignal::Next)
            }
            MirStmt::ExprStmt(e) => {
                let _ = self.eval_expr(e)?;
                Ok(FlowSignal::Next)
            }
            MirStmt::Seq(s1, s2) => match self.exec_stmt(s1)? {
                FlowSignal::Next => self.exec_stmt(s2),
                other => Ok(other),
            },
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                let cv = self.eval_expr(cond)?;
                if Self::expect_bool(&cv)? {
                    self.exec_stmt(then_s)
                } else {
                    self.exec_stmt(else_s)
                }
            }
            MirStmt::While { cond, step, body } => loop {
                self.tick()?;
                let cv = self.eval_expr(cond)?;
                if !Self::expect_bool(&cv)? {
                    return Ok(FlowSignal::Next);
                }
                match self.exec_stmt(body)? {
                    FlowSignal::Next | FlowSignal::Continue => {
                        if let Some(step_s) = step {
                            match self.exec_stmt(step_s)? {
                                FlowSignal::Next => {}
                                other => return Ok(other),
                            }
                        }
                    }
                    FlowSignal::Break => return Ok(FlowSignal::Next),
                    FlowSignal::Return(v) => return Ok(FlowSignal::Return(v)),
                }
            },
            MirStmt::Break => Ok(FlowSignal::Break),
            MirStmt::Continue => Ok(FlowSignal::Continue),
            MirStmt::Return(e) => {
                let v = self.eval_expr(e)?;
                Ok(FlowSignal::Return(v))
            }
        }
    }

    fn eval_expr(&mut self, expr: &MirExpr) -> Result<RuntimeVal, InterpFault> {
        self.tick()?;
        match expr {
            MirExpr::NumLit(n) => Ok(RuntimeVal::Num(*n)),
            MirExpr::BoolLit(b) => Ok(RuntimeVal::Bool(*b)),
            MirExpr::StrLit(s) => Ok(RuntimeVal::Str(s.clone())),
            MirExpr::UnitLit => Ok(RuntimeVal::Unit),
            MirExpr::Var(name) => self
                .frames
                .last()
                .and_then(|f| f.get(name))
                .cloned()
                .ok_or_else(|| InterpFault::Crash(format!("Unbound MIR local '{name}'"))),
            MirExpr::Unary { op, expr: inner } => {
                let v = self.eval_expr(inner)?;
                match op {
                    UnOp::Neg => Ok(RuntimeVal::Num(-Self::expect_num(&v)?)),
                    UnOp::Not => Ok(RuntimeVal::Bool(!Self::expect_bool(&v)?)),
                    UnOp::BitNot => Ok(RuntimeVal::Num(f64::from(!js_to_int32(Self::expect_num(
                        &v,
                    )?)))),
                }
            }
            MirExpr::Binary { op, lhs, rhs } => match op {
                BinOp::And => {
                    let lv = Self::expect_bool(&self.eval_expr(lhs)?)?;
                    if !lv {
                        Ok(RuntimeVal::Bool(false))
                    } else {
                        Ok(RuntimeVal::Bool(Self::expect_bool(&self.eval_expr(rhs)?)?))
                    }
                }
                BinOp::Or => {
                    let lv = Self::expect_bool(&self.eval_expr(lhs)?)?;
                    if lv {
                        Ok(RuntimeVal::Bool(true))
                    } else {
                        Ok(RuntimeVal::Bool(Self::expect_bool(&self.eval_expr(rhs)?)?))
                    }
                }
                BinOp::Eq => {
                    let mark = self.shadow_roots.len();
                    let res = (|| {
                        let lv = self.eval_expr(lhs)?;
                        self.pin_temp(&lv);
                        let rv = self.eval_expr(rhs)?;
                        Ok(RuntimeVal::Bool(lv.js_strict_eq(&rv)))
                    })();
                    self.shadow_roots.truncate(mark);
                    res
                }
                BinOp::Ne => {
                    let mark = self.shadow_roots.len();
                    let res = (|| {
                        let lv = self.eval_expr(lhs)?;
                        self.pin_temp(&lv);
                        let rv = self.eval_expr(rhs)?;
                        Ok(RuntimeVal::Bool(!lv.js_strict_eq(&rv)))
                    })();
                    self.shadow_roots.truncate(mark);
                    res
                }
                BinOp::StrConcat => {
                    let ls = Self::expect_str(&self.eval_expr(lhs)?)?;
                    let rs = Self::expect_str(&self.eval_expr(rhs)?)?;
                    Ok(RuntimeVal::Str(format!("{ls}{rs}")))
                }
                _ => {
                    let a = Self::expect_num(&self.eval_expr(lhs)?)?;
                    let b = Self::expect_num(&self.eval_expr(rhs)?)?;
                    match op {
                        BinOp::Add => Ok(RuntimeVal::Num(a + b)),
                        BinOp::Sub => Ok(RuntimeVal::Num(a - b)),
                        BinOp::Mul => Ok(RuntimeVal::Num(a * b)),
                        BinOp::Div => Ok(RuntimeVal::Num(a / b)),
                        BinOp::Rem => Ok(RuntimeVal::Num(a % b)),
                        BinOp::Lt => Ok(RuntimeVal::Bool(a < b)),
                        BinOp::Le => Ok(RuntimeVal::Bool(a <= b)),
                        BinOp::Gt => Ok(RuntimeVal::Bool(a > b)),
                        BinOp::Ge => Ok(RuntimeVal::Bool(a >= b)),
                        BinOp::BitAnd => {
                            Ok(RuntimeVal::Num(f64::from(js_to_int32(a) & js_to_int32(b))))
                        }
                        BinOp::BitOr => {
                            Ok(RuntimeVal::Num(f64::from(js_to_int32(a) | js_to_int32(b))))
                        }
                        BinOp::BitXor => {
                            Ok(RuntimeVal::Num(f64::from(js_to_int32(a) ^ js_to_int32(b))))
                        }
                        BinOp::Shl => {
                            let s = js_to_uint32(b) & 31;
                            Ok(RuntimeVal::Num(f64::from(js_to_int32(a).wrapping_shl(s))))
                        }
                        BinOp::ShrSigned => {
                            let s = js_to_uint32(b) & 31;
                            Ok(RuntimeVal::Num(f64::from(js_to_int32(a).wrapping_shr(s))))
                        }
                        BinOp::ShrUnsigned => {
                            let s = js_to_uint32(b) & 31;
                            Ok(RuntimeVal::Num(f64::from(js_to_uint32(a).wrapping_shr(s))))
                        }
                        BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne | BinOp::StrConcat => {
                            unreachable!()
                        }
                    }
                }
            },
            MirExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                if Self::expect_bool(&self.eval_expr(cond)?)? {
                    self.eval_expr(then_e)
                } else {
                    self.eval_expr(else_e)
                }
            }
            MirExpr::Call { callee, args } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let mut eval_args = Vec::with_capacity(args.len());
                    for a in args {
                        let v = self.eval_expr(a)?;
                        self.pin_temp(&v);
                        eval_args.push(v);
                    }
                    self.call_named(callee, eval_args)
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirExpr::MakeClosure {
                func_name,
                env_record,
                captures,
                ..
            } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let mut fields = BTreeMap::new();
                    for (fname, fexpr) in captures {
                        let v = self.eval_expr(fexpr)?;
                        self.pin_temp(&v);
                        fields.insert(fname.clone(), v);
                    }
                    let env_ptr = self.alloc_obj(
                        HeapObj::Record {
                            record_name: env_record.clone(),
                            fields,
                        },
                        &[],
                    )?;
                    self.shadow_roots.push(env_ptr);
                    let clo_ptr = self.alloc_obj(
                        HeapObj::Closure {
                            func_name: func_name.clone(),
                            env_ptr,
                        },
                        &[],
                    )?;
                    Ok(RuntimeVal::Ptr(clo_ptr))
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirExpr::CallClosure { closure, args, .. } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let clo_val = self.eval_expr(closure)?;
                    self.pin_temp(&clo_val);
                    let mut eval_args = Vec::with_capacity(args.len() + 1);
                    let clo_ptr = Self::expect_ptr(&clo_val)?;
                    let (fn_name, env_ptr) = match self.heap.get(clo_ptr) {
                        Some(HeapObj::Closure { func_name, env_ptr }) => {
                            (func_name.clone(), *env_ptr)
                        }
                        _ => return Err(InterpFault::Crash("Invalid closure BlockId".to_string())),
                    };
                    self.shadow_roots.push(env_ptr);
                    eval_args.push(RuntimeVal::Ptr(env_ptr));
                    for a in args {
                        let v = self.eval_expr(a)?;
                        self.pin_temp(&v);
                        eval_args.push(v);
                    }
                    self.call_named(&fn_name, eval_args)
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirExpr::AllocArray { elems, .. } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let mut vals = Vec::with_capacity(elems.len());
                    for e in elems {
                        let v = self.eval_expr(e)?;
                        self.pin_temp(&v);
                        vals.push(v);
                    }
                    let id = self.alloc_obj(HeapObj::Array(vals), &[])?;
                    Ok(RuntimeVal::Ptr(id))
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirExpr::ArrayGet { array, index, .. } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let arr_v = self.eval_expr(array)?;
                    self.pin_temp(&arr_v);
                    let idx_v = self.eval_expr(index)?;
                    let ptr = Self::expect_ptr(&arr_v)?;
                    match self.heap.get(ptr) {
                        Some(HeapObj::Array(elems)) => {
                            let idx = Self::checked_index_in_bounds(&idx_v, elems.len())?;
                            Ok(elems[idx].clone())
                        }
                        _ => Err(InterpFault::Crash("Invalid array BlockId".to_string())),
                    }
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirExpr::ArrayLen { array } => {
                let arr_v = self.eval_expr(array)?;
                let ptr = Self::expect_ptr(&arr_v)?;
                match self.heap.get(ptr) {
                    Some(HeapObj::Array(elems)) => Ok(RuntimeVal::Num(elems.len() as f64)),
                    _ => Err(InterpFault::Crash("Invalid array BlockId".to_string())),
                }
            }
            MirExpr::StrLen { str_expr } => {
                let s = Self::expect_str(&self.eval_expr(str_expr)?)?;
                Ok(RuntimeVal::Num(s.encode_utf16().count() as f64))
            }
            MirExpr::AllocRecord {
                record_name,
                fields,
            } => {
                let mark = self.shadow_roots.len();
                let res = (|| {
                    let mut map = BTreeMap::new();
                    for (fname, fexpr) in fields {
                        let v = self.eval_expr(fexpr)?;
                        self.pin_temp(&v);
                        map.insert(fname.clone(), v);
                    }
                    let id = self.alloc_obj(
                        HeapObj::Record {
                            record_name: record_name.clone(),
                            fields: map,
                        },
                        &[],
                    )?;
                    Ok(RuntimeVal::Ptr(id))
                })();
                self.shadow_roots.truncate(mark);
                res
            }
            MirExpr::RecordGet { record, field, .. } => {
                let rec_v = self.eval_expr(record)?;
                let ptr = Self::expect_ptr(&rec_v)?;
                match self.heap.get(ptr) {
                    Some(HeapObj::Record { fields, .. }) => fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| InterpFault::Crash(format!("Missing field '{field}'"))),
                    _ => Err(InterpFault::Crash("Invalid record BlockId".to_string())),
                }
            }
        }
    }

    fn expect_num(v: &RuntimeVal) -> Result<f64, InterpFault> {
        match v {
            RuntimeVal::Num(n) => Ok(*n),
            other => Err(InterpFault::Crash(format!("Expected Num, got {other:?}"))),
        }
    }

    fn expect_bool(v: &RuntimeVal) -> Result<bool, InterpFault> {
        match v {
            RuntimeVal::Bool(b) => Ok(*b),
            other => Err(InterpFault::Crash(format!("Expected Bool, got {other:?}"))),
        }
    }

    fn expect_str(v: &RuntimeVal) -> Result<String, InterpFault> {
        match v {
            RuntimeVal::Str(s) => Ok(s.clone()),
            other => Err(InterpFault::Crash(format!("Expected Str, got {other:?}"))),
        }
    }

    fn expect_ptr(v: &RuntimeVal) -> Result<u64, InterpFault> {
        match v {
            RuntimeVal::Ptr(id) => Ok(*id),
            other => Err(InterpFault::Crash(format!("Expected Ptr, got {other:?}"))),
        }
    }

    fn checked_index_in_bounds(v: &RuntimeVal, len: usize) -> Result<usize, InterpFault> {
        let n = Self::expect_num(v)?;
        if !n.is_finite() || n < 0.0 || n.fract() != 0.0 || n >= (len as f64) {
            return Err(InterpFault::Panic(format!(
                "Array index {n} out of bounds (len {len})"
            )));
        }
        let idx = n as usize;
        if idx >= len {
            return Err(InterpFault::Panic(format!(
                "Array index {idx} out of bounds (len {len})"
            )));
        }
        Ok(idx)
    }
}
