//! Lowering from Typed JavaScript AST to Structured `JS-MIR` with alpha-renaming,
//! mutable upvalue cell boxing, and full closure conversion.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::frontend::ast::{JsBinOp, JsExpr, JsFunction, JsProgram, JsStmt, JsType, JsUnOp};
use crate::frontend::typecheck::types_compatible;
use crate::ir::{BinOp, MirExpr, MirFunction, MirProgram, MirStmt, MirType, RecordDef, UnOp};

fn mir_type_mangle(ty: &MirType) -> String {
    match ty {
        MirType::Num => "Num".to_string(),
        MirType::Bool => "Bool".to_string(),
        MirType::Str => "Str".to_string(),
        MirType::Unit => "Unit".to_string(),
        MirType::Record(n) => format!("Rec_{}_{n}", n.len()),
        MirType::Array(inner) => format!("Arr_{}", mir_type_mangle(inner)),
        MirType::Closure { params, ret } => {
            let ps: Vec<String> = params.iter().map(mir_type_mangle).collect();
            format!(
                "Clo_{}_{}_Ret_{}",
                params.len(),
                ps.join("_"),
                mir_type_mangle(ret)
            )
        }
    }
}
/// Lower a statically typechecked `JsProgram` into a closed `MirProgram`.
pub fn lower_to_mir(prog: &JsProgram) -> Result<MirProgram, String> {
    let mut ctx = LowerCtx::new(prog);
    ctx.lower_all()
}

#[derive(Clone)]
struct VarEntry {
    mir_name: String,
    js_ty: JsType,
    mir_ty: MirType,
    cell_record: Option<String>, // Some("__Cell_...") if boxed for mutable closure capture
}

struct LowerCtx<'a> {
    prog: &'a JsProgram,
    records: BTreeMap<String, RecordDef>,
    lifted_functions: Vec<MirFunction>,
    fn_sigs: HashMap<String, (Vec<MirType>, MirType, JsType)>,
    used_axioms: BTreeSet<String>,
    counter: usize,
}

impl<'a> LowerCtx<'a> {
    fn new(prog: &'a JsProgram) -> Self {
        Self {
            prog,
            records: BTreeMap::new(),
            lifted_functions: Vec::new(),
            fn_sigs: HashMap::new(),
            used_axioms: BTreeSet::new(),
            counter: 0,
        }
    }

    fn fresh_id(&mut self, prefix: &str) -> String {
        let id = self.counter;
        self.counter += 1;
        format!("{prefix}_{id}")
    }

    fn lower_all(&mut self) -> Result<MirProgram, String> {
        // Register named record aliases first
        for alias in &self.prog.type_aliases {
            let _ = self.lower_type(&alias.ty)?;
        }

        // Pre-register top-level function signatures
        for f in &self.prog.functions {
            let p_tys: Result<Vec<MirType>, String> =
                f.params.iter().map(|(_, t)| self.lower_type(t)).collect();
            let ret_mir = self.lower_type(&f.ret_ty)?;
            let fn_js_ty = JsType::Function {
                params: f.params.iter().map(|(_, t)| t.clone()).collect(),
                ret: Box::new(f.ret_ty.clone()),
            };
            self.fn_sigs
                .insert(f.name.clone(), (p_tys?, ret_mir, fn_js_ty));
        }

        let mut top_functions = Vec::new();
        for f in &self.prog.functions {
            top_functions.push(self.lower_top_function(f)?);
        }

        let mut all_functions = self.lifted_functions.clone();
        all_functions.extend(top_functions);

        Ok(MirProgram {
            records: self.records.values().cloned().collect(),
            functions: all_functions,
            required_axioms: self.used_axioms.iter().cloned().collect(),
        })
    }

    fn lower_type(&mut self, ty: &JsType) -> Result<MirType, String> {
        match ty {
            JsType::Number => Ok(MirType::Num),
            JsType::Boolean => Ok(MirType::Bool),
            JsType::String => Ok(MirType::Str),
            JsType::Void => Ok(MirType::Unit),
            JsType::Array(elem) => Ok(MirType::Array(Box::new(self.lower_type(elem)?))),
            JsType::Record { name, fields } => {
                let mut mir_fields = Vec::with_capacity(fields.len());
                for (fname, fty) in fields {
                    mir_fields.push((fname.clone(), self.lower_type(fty)?));
                }
                let rec_name = if let Some(n) = name {
                    n.clone()
                } else if let Some(alias) = self
                    .prog
                    .type_aliases
                    .iter()
                    .find(|a| types_compatible(&a.ty, ty))
                {
                    return self.lower_type(&alias.ty);
                } else {
                    mir_fields.sort_by(|(a, _), (b, _)| a.cmp(b));
                    let field_sig: Vec<String> = mir_fields
                        .iter()
                        .map(|(k, mt)| format!("{}_{k}_{}", k.len(), mir_type_mangle(mt)))
                        .collect();
                    format!("AnonRec_{}", field_sig.join("_"))
                };
                if !self.records.contains_key(&rec_name) {
                    self.records.insert(
                        rec_name.clone(),
                        RecordDef {
                            name: rec_name.clone(),
                            fields: mir_fields,
                        },
                    );
                }
                Ok(MirType::Record(rec_name))
            }
            JsType::Function { params, ret } => {
                let ps: Result<Vec<MirType>, String> =
                    params.iter().map(|p| self.lower_type(p)).collect();
                let r = self.lower_type(ret)?;
                Ok(MirType::Closure {
                    params: ps?,
                    ret: Box::new(r),
                })
            }
        }
    }

    fn ensure_cell_record(&mut self, val_ty: &MirType) -> String {
        let suffix = mir_type_mangle(val_ty);
        let cell_name = format!("Cell_{suffix}");
        if !self.records.contains_key(&cell_name) {
            self.records.insert(
                cell_name.clone(),
                RecordDef {
                    name: cell_name.clone(),
                    fields: vec![("value".to_string(), val_ty.clone())],
                },
            );
        }
        cell_name
    }

    fn lower_top_function(&mut self, func: &JsFunction) -> Result<MirFunction, String> {
        let mut captured_and_mutated = BTreeSet::new();
        collect_captured_mutated_in_stmts(&func.body, &mut captured_and_mutated);

        let mut scopes: Vec<HashMap<String, VarEntry>> = vec![HashMap::new()];
        let mut mir_params = Vec::new();
        let mut prologue = Vec::new();

        for (pname, pty) in &func.params {
            let mty = self.lower_type(pty)?;
            let raw_param = format!("p_{pname}");
            mir_params.push((raw_param.clone(), mty.clone()));
            if captured_and_mutated.contains(pname) {
                let cell_rec = self.ensure_cell_record(&mty);
                let cell_var = self.fresh_id(&format!("cell_{pname}"));
                prologue.push(MirStmt::Let {
                    name: cell_var.clone(),
                    ty: MirType::Record(cell_rec.clone()),
                    init: MirExpr::AllocRecord {
                        record_name: cell_rec.clone(),
                        fields: vec![("value".to_string(), MirExpr::Var(raw_param))],
                    },
                });
                scopes[0].insert(
                    pname.clone(),
                    VarEntry {
                        mir_name: cell_var,
                        js_ty: pty.clone(),
                        mir_ty: mty,
                        cell_record: Some(cell_rec),
                    },
                );
            } else {
                scopes[0].insert(
                    pname.clone(),
                    VarEntry {
                        mir_name: raw_param,
                        js_ty: pty.clone(),
                        mir_ty: mty,
                        cell_record: None,
                    },
                );
            }
        }

        let body_stmt = self.lower_stmt_list(&func.body, &mut scopes, &captured_and_mutated)?;
        let ret_ty = self.lower_type(&func.ret_ty)?;
        let mut full_stmts = prologue;
        full_stmts.push(body_stmt);
        if ret_ty == MirType::Unit {
            full_stmts.push(MirStmt::Return(MirExpr::UnitLit));
        }

        Ok(MirFunction {
            name: func.name.clone(),
            params: mir_params,
            ret_ty,
            body: seq_from_vec(full_stmts),
        })
    }

    fn lower_stmt_list(
        &mut self,
        stmts: &[JsStmt],
        scopes: &mut Vec<HashMap<String, VarEntry>>,
        captured_mutated: &BTreeSet<String>,
    ) -> Result<MirStmt, String> {
        let mut out = Vec::new();
        for s in stmts {
            out.push(self.lower_stmt(s, scopes, captured_mutated)?);
        }
        Ok(seq_from_vec(out))
    }

    fn lower_stmt(
        &mut self,
        stmt: &JsStmt,
        scopes: &mut Vec<HashMap<String, VarEntry>>,
        captured_mutated: &BTreeSet<String>,
    ) -> Result<MirStmt, String> {
        match stmt {
            JsStmt::VarDecl { name, ty, init, .. } => {
                let (mir_init, inferred_js_ty) = self.lower_expr(init, ty.as_ref(), scopes)?;
                let final_js_ty = ty.clone().unwrap_or(inferred_js_ty);
                let mty = self.lower_type(&final_js_ty)?;
                let uniq = self.fresh_id(&format!("v_{name}"));

                if captured_mutated.contains(name) {
                    let cell_rec = self.ensure_cell_record(&mty);
                    scopes.last_mut().unwrap().insert(
                        name.clone(),
                        VarEntry {
                            mir_name: uniq.clone(),
                            js_ty: final_js_ty,
                            mir_ty: mty,
                            cell_record: Some(cell_rec.clone()),
                        },
                    );
                    Ok(MirStmt::Let {
                        name: uniq,
                        ty: MirType::Record(cell_rec.clone()),
                        init: MirExpr::AllocRecord {
                            record_name: cell_rec,
                            fields: vec![("value".to_string(), mir_init)],
                        },
                    })
                } else {
                    scopes.last_mut().unwrap().insert(
                        name.clone(),
                        VarEntry {
                            mir_name: uniq.clone(),
                            js_ty: final_js_ty,
                            mir_ty: mty.clone(),
                            cell_record: None,
                        },
                    );
                    Ok(MirStmt::Let {
                        name: uniq,
                        ty: mty,
                        init: mir_init,
                    })
                }
            }
            JsStmt::Assign { name, value } => {
                let entry = lookup_entry(name, scopes)
                    .ok_or_else(|| format!("Unknown variable '{name}' in lowering"))?
                    .clone();
                let (mir_val, _) = self.lower_expr(value, Some(&entry.js_ty), scopes)?;
                if let Some(cell_rec) = entry.cell_record {
                    Ok(MirStmt::RecordSet {
                        record: MirExpr::Var(entry.mir_name),
                        record_name: cell_rec,
                        field: "value".to_string(),
                        value: mir_val,
                    })
                } else {
                    Ok(MirStmt::Assign {
                        name: entry.mir_name,
                        value: mir_val,
                    })
                }
            }
            JsStmt::IndexAssign {
                array,
                index,
                value,
            } => {
                let (m_arr, arr_ty) = self.lower_expr(array, None, scopes)?;
                let elem_hint = match &arr_ty {
                    JsType::Array(inner) => Some(inner.as_ref()),
                    _ => None,
                };
                let (m_idx, _) = self.lower_expr(index, None, scopes)?;
                let (m_val, _) = self.lower_expr(value, elem_hint, scopes)?;
                Ok(MirStmt::ArraySet {
                    array: m_arr,
                    index: m_idx,
                    value: m_val,
                })
            }
            JsStmt::MemberAssign {
                object,
                field,
                value,
            } => {
                let (m_obj, obj_ty) = self.lower_expr(object, None, scopes)?;
                let m_rec_ty = self.lower_type(&obj_ty)?;
                let rec_name = match m_rec_ty {
                    MirType::Record(n) => n,
                    other => return Err(format!("Expected record in MemberAssign, got {other:?}")),
                };
                let (m_val, _) = self.lower_expr(value, None, scopes)?;
                Ok(MirStmt::RecordSet {
                    record: m_obj,
                    record_name: rec_name,
                    field: field.clone(),
                    value: m_val,
                })
            }
            JsStmt::ArrayPush { array, value } => {
                let (m_arr, _) = self.lower_expr(array, None, scopes)?;
                let (m_val, _) = self.lower_expr(value, None, scopes)?;
                Ok(MirStmt::ArrayPush {
                    array: m_arr,
                    value: m_val,
                })
            }
            JsStmt::ConsoleLog(e) => {
                self.used_axioms.insert("host.console.log".to_string());
                let (me, jty) = self.lower_expr(e, None, scopes)?;
                let mty = self.lower_type(&jty)?;
                Ok(MirStmt::Print { expr: me, ty: mty })
            }
            JsStmt::ExprStmt(e) => {
                let (me, _) = self.lower_expr(e, None, scopes)?;
                Ok(MirStmt::ExprStmt(me))
            }
            JsStmt::Block(inner) => {
                scopes.push(HashMap::new());
                let s = self.lower_stmt_list(inner, scopes, captured_mutated)?;
                scopes.pop();
                Ok(s)
            }
            JsStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (mc, _) = self.lower_expr(cond, None, scopes)?;
                scopes.push(HashMap::new());
                let mt = self.lower_stmt_list(then_branch, scopes, captured_mutated)?;
                scopes.pop();
                scopes.push(HashMap::new());
                let me = self.lower_stmt_list(else_branch, scopes, captured_mutated)?;
                scopes.pop();
                Ok(MirStmt::If {
                    cond: mc,
                    then_s: Box::new(mt),
                    else_s: Box::new(me),
                })
            }
            JsStmt::While { cond, body } => {
                let (mc, _) = self.lower_expr(cond, None, scopes)?;
                scopes.push(HashMap::new());
                let mb = self.lower_stmt_list(body, scopes, captured_mutated)?;
                scopes.pop();
                Ok(MirStmt::While {
                    cond: mc,
                    step: None,
                    body: Box::new(mb),
                })
            }
            JsStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                scopes.push(HashMap::new());
                let mut parts = Vec::new();
                if let Some(init_s) = init {
                    parts.push(self.lower_stmt(init_s, scopes, captured_mutated)?);
                }
                let (mc, _) = self.lower_expr(cond, None, scopes)?;
                let mstep = match step {
                    Some(st) => Some(Box::new(self.lower_stmt(st, scopes, captured_mutated)?)),
                    None => None,
                };
                let mbody = self.lower_stmt_list(body, scopes, captured_mutated)?;
                scopes.pop();
                parts.push(MirStmt::While {
                    cond: mc,
                    step: mstep,
                    body: Box::new(mbody),
                });
                Ok(seq_from_vec(parts))
            }
            JsStmt::Break => Ok(MirStmt::Break),
            JsStmt::Continue => Ok(MirStmt::Continue),
            JsStmt::Return(None) => Ok(MirStmt::Return(MirExpr::UnitLit)),
            JsStmt::Return(Some(e)) => {
                let (me, _) = self.lower_expr(e, None, scopes)?;
                Ok(MirStmt::Return(me))
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &JsExpr,
        hint: Option<&JsType>,
        scopes: &mut Vec<HashMap<String, VarEntry>>,
    ) -> Result<(MirExpr, JsType), String> {
        match expr {
            JsExpr::Num(n) => Ok((MirExpr::NumLit(*n), JsType::Number)),
            JsExpr::Bool(b) => Ok((MirExpr::BoolLit(*b), JsType::Boolean)),
            JsExpr::Str(s) => Ok((MirExpr::StrLit(s.clone()), JsType::String)),
            JsExpr::Ident(name) => {
                if let Some(entry) = lookup_entry(name, scopes).cloned() {
                    if let Some(cell_rec) = entry.cell_record {
                        Ok((
                            MirExpr::RecordGet {
                                record: Box::new(MirExpr::Var(entry.mir_name)),
                                record_name: cell_rec,
                                field: "value".to_string(),
                                field_ty: entry.mir_ty,
                            },
                            entry.js_ty,
                        ))
                    } else {
                        Ok((MirExpr::Var(entry.mir_name), entry.js_ty))
                    }
                } else if let Some((p_tys, r_ty, fn_js_ty)) = self.fn_sigs.get(name).cloned() {
                    // Wrap named top-level function as a zero-capture closure when used as a value
                    let env_rec = self.ensure_empty_env_record();
                    let wrapper_name = self.fresh_id(&format!("fnwrap_{name}"));
                    let mut wrapper_params =
                        vec![("__env".to_string(), MirType::Record(env_rec.clone()))];
                    let mut call_args = Vec::new();
                    for (idx, pt) in p_tys.iter().enumerate() {
                        let pn = format!("arg_{idx}");
                        wrapper_params.push((pn.clone(), pt.clone()));
                        call_args.push(MirExpr::Var(pn));
                    }
                    self.lifted_functions.push(MirFunction {
                        name: wrapper_name.clone(),
                        params: wrapper_params,
                        ret_ty: r_ty.clone(),
                        body: MirStmt::Return(MirExpr::Call {
                            callee: name.clone(),
                            args: call_args,
                        }),
                    });
                    Ok((
                        MirExpr::MakeClosure {
                            func_name: wrapper_name,
                            env_record: env_rec,
                            captures: Vec::new(),
                            param_types: p_tys,
                            ret_type: r_ty,
                        },
                        fn_js_ty,
                    ))
                } else {
                    Err(format!("Unknown identifier '{name}' during lowering"))
                }
            }
            JsExpr::Unary { op, expr: inner } => {
                let (mi, ity) = self.lower_expr(inner, None, scopes)?;
                let mop = match op {
                    JsUnOp::Neg => UnOp::Neg,
                    JsUnOp::Not => UnOp::Not,
                    JsUnOp::BitNot => UnOp::BitNot,
                };
                Ok((
                    MirExpr::Unary {
                        op: mop,
                        expr: Box::new(mi),
                    },
                    ity,
                ))
            }
            JsExpr::Binary { op, lhs, rhs } => {
                let (ml, lty) = self.lower_expr(lhs, None, scopes)?;
                let (mr, _) = self.lower_expr(rhs, None, scopes)?;
                let (mop, out_ty) = match op {
                    JsBinOp::Add if lty == JsType::String => (BinOp::StrConcat, JsType::String),
                    JsBinOp::Add => (BinOp::Add, JsType::Number),
                    JsBinOp::Sub => (BinOp::Sub, JsType::Number),
                    JsBinOp::Mul => (BinOp::Mul, JsType::Number),
                    JsBinOp::Div => (BinOp::Div, JsType::Number),
                    JsBinOp::Rem => (BinOp::Rem, JsType::Number),
                    JsBinOp::StrictEq => (BinOp::Eq, JsType::Boolean),
                    JsBinOp::StrictNe => (BinOp::Ne, JsType::Boolean),
                    JsBinOp::Lt => (BinOp::Lt, JsType::Boolean),
                    JsBinOp::Le => (BinOp::Le, JsType::Boolean),
                    JsBinOp::Gt => (BinOp::Gt, JsType::Boolean),
                    JsBinOp::Ge => (BinOp::Ge, JsType::Boolean),
                    JsBinOp::And => (BinOp::And, JsType::Boolean),
                    JsBinOp::Or => (BinOp::Or, JsType::Boolean),
                    JsBinOp::BitAnd => (BinOp::BitAnd, JsType::Number),
                    JsBinOp::BitOr => (BinOp::BitOr, JsType::Number),
                    JsBinOp::BitXor => (BinOp::BitXor, JsType::Number),
                    JsBinOp::Shl => (BinOp::Shl, JsType::Number),
                    JsBinOp::Shr => (BinOp::ShrSigned, JsType::Number),
                    JsBinOp::UShr => (BinOp::ShrUnsigned, JsType::Number),
                };
                Ok((
                    MirExpr::Binary {
                        op: mop,
                        lhs: Box::new(ml),
                        rhs: Box::new(mr),
                    },
                    out_ty,
                ))
            }
            JsExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                let (mc, _) = self.lower_expr(cond, None, scopes)?;
                let (mt, tty) = self.lower_expr(then_e, hint, scopes)?;
                let (me, _) = self.lower_expr(else_e, hint, scopes)?;
                Ok((
                    MirExpr::Ternary {
                        cond: Box::new(mc),
                        then_e: Box::new(mt),
                        else_e: Box::new(me),
                    },
                    tty,
                ))
            }
            JsExpr::Call { callee, args } => {
                // Direct top-level call fast path when `callee` is a known top-level function not shadowed by a local
                if let JsExpr::Ident(fn_name) = callee.as_ref() {
                    if lookup_entry(fn_name, scopes).is_none() {
                        if let Some((_, _, fn_js_ty)) = self.fn_sigs.get(fn_name).cloned() {
                            let ret_js_ty = match fn_js_ty {
                                JsType::Function { ret, .. } => *ret,
                                _ => JsType::Void,
                            };
                            let mut m_args = Vec::new();
                            for a in args {
                                m_args.push(self.lower_expr(a, None, scopes)?.0);
                            }
                            return Ok((
                                MirExpr::Call {
                                    callee: fn_name.clone(),
                                    args: m_args,
                                },
                                ret_js_ty,
                            ));
                        }
                    }
                }
                // Otherwise closure call!
                let (m_clo, clo_ty) = self.lower_expr(callee, None, scopes)?;
                let ret_js_ty = match clo_ty {
                    JsType::Function { ret, .. } => *ret,
                    other => return Err(format!("Expected function type in call, got {other:?}")),
                };
                let ret_mir = self.lower_type(&ret_js_ty)?;
                let mut m_args = Vec::new();
                for a in args {
                    m_args.push(self.lower_expr(a, None, scopes)?.0);
                }
                Ok((
                    MirExpr::CallClosure {
                        closure: Box::new(m_clo),
                        args: m_args,
                        ret_type: ret_mir,
                    },
                    ret_js_ty,
                ))
            }
            JsExpr::ArrayLit(elems) => {
                let mut m_elems = Vec::new();
                let mut elem_js_ty = match hint {
                    Some(JsType::Array(t)) => (**t).clone(),
                    _ => JsType::Number,
                };
                for (idx, el) in elems.iter().enumerate() {
                    let (me, ety) = self.lower_expr(el, Some(&elem_js_ty), scopes)?;
                    if idx == 0 {
                        elem_js_ty = ety;
                    }
                    m_elems.push(me);
                }
                let elem_mir = self.lower_type(&elem_js_ty)?;
                Ok((
                    MirExpr::AllocArray {
                        elem_ty: elem_mir,
                        elems: m_elems,
                    },
                    JsType::Array(Box::new(elem_js_ty)),
                ))
            }
            JsExpr::RecordLit(fields) => {
                let mut m_fields = Vec::new();
                let mut js_fields = Vec::new();
                for (fname, fexpr) in fields {
                    let (me, fty) = self.lower_expr(fexpr, None, scopes)?;
                    m_fields.push((fname.clone(), me));
                    js_fields.push((fname.clone(), fty));
                }
                let rec_js_ty = JsType::Record {
                    name: None,
                    fields: js_fields,
                };
                let rec_mir = self.lower_type(&rec_js_ty)?;
                let rec_name = match rec_mir {
                    MirType::Record(n) => n,
                    _ => unreachable!(),
                };
                // Reorder `m_fields` to match canonical `RecordDef` field declaration order
                let schema_fields = self.records.get(&rec_name).unwrap().fields.clone();
                let mut ordered = Vec::new();
                for (sf_name, _) in &schema_fields {
                    let (_, expr_val) = m_fields
                        .iter()
                        .find(|(k, _)| k == sf_name)
                        .cloned()
                        .ok_or_else(|| {
                            format!("Missing field '{sf_name}' in record '{rec_name}'")
                        })?;
                    ordered.push((sf_name.clone(), expr_val));
                }
                Ok((
                    MirExpr::AllocRecord {
                        record_name: rec_name,
                        fields: ordered,
                    },
                    rec_js_ty,
                ))
            }
            JsExpr::Index { array, index } => {
                let (m_arr, arr_ty) = self.lower_expr(array, None, scopes)?;
                let (m_idx, _) = self.lower_expr(index, None, scopes)?;
                let elem_js = match arr_ty {
                    JsType::Array(inner) => *inner,
                    other => return Err(format!("Cannot index non-array {other:?}")),
                };
                let elem_mir = self.lower_type(&elem_js)?;
                Ok((
                    MirExpr::ArrayGet {
                        array: Box::new(m_arr),
                        index: Box::new(m_idx),
                        elem_ty: elem_mir,
                    },
                    elem_js,
                ))
            }
            JsExpr::Member { object, field } => {
                let (m_obj, obj_ty) = self.lower_expr(object, None, scopes)?;
                match obj_ty {
                    JsType::Array(_) if field == "length" => Ok((
                        MirExpr::ArrayLen {
                            array: Box::new(m_obj),
                        },
                        JsType::Number,
                    )),
                    JsType::String if field == "length" => Ok((
                        MirExpr::StrLen {
                            str_expr: Box::new(m_obj),
                        },
                        JsType::Number,
                    )),
                    JsType::Record { .. } => {
                        let m_rec = self.lower_type(&obj_ty)?;
                        let rec_name = match m_rec {
                            MirType::Record(n) => n,
                            _ => unreachable!(),
                        };
                        let (_, field_mir_ty) = self
                            .records
                            .get(&rec_name)
                            .and_then(|r| r.fields.iter().find(|(k, _)| k == field))
                            .cloned()
                            .ok_or_else(|| format!("Unknown field '{field}' on '{rec_name}'"))?;
                        let field_js_ty = match &obj_ty {
                            JsType::Record { fields, .. } => fields
                                .iter()
                                .find(|(k, _)| k == field)
                                .map(|(_, t)| t.clone())
                                .unwrap_or(JsType::Number),
                            _ => JsType::Number,
                        };
                        Ok((
                            MirExpr::RecordGet {
                                record: Box::new(m_obj),
                                record_name: rec_name,
                                field: field.clone(),
                                field_ty: field_mir_ty,
                            },
                            field_js_ty,
                        ))
                    }
                    other => Err(format!("Unsupported member '.{field}' on {other:?}")),
                }
            }
            JsExpr::ArrowFn {
                params,
                ret_ty,
                body,
            } => self.lower_closure(params, ret_ty, body, scopes),
        }
    }

    fn ensure_empty_env_record(&mut self) -> String {
        let name = "Env_Empty".to_string();
        if !self.records.contains_key(&name) {
            self.records.insert(
                name.clone(),
                RecordDef {
                    name: name.clone(),
                    fields: Vec::new(),
                },
            );
        }
        name
    }

    fn lower_closure(
        &mut self,
        params: &[(String, JsType)],
        ret_ty: &JsType,
        body: &[JsStmt],
        outer_scopes: &[HashMap<String, VarEntry>],
    ) -> Result<(MirExpr, JsType), String> {
        let param_names: BTreeSet<String> = params.iter().map(|(n, _)| n.clone()).collect();
        let mut free_vars = BTreeSet::new();
        collect_free_vars_in_stmts(body, &param_names, &mut free_vars);

        let env_rec_name = self.fresh_id("Env_Clo");
        let closure_fn_name = self.fresh_id("closure_fn");

        let mut env_fields_def = Vec::new();
        let mut capture_inits = Vec::new();
        let mut inner_scope: HashMap<String, VarEntry> = HashMap::new();
        let mut unpack_stmts = Vec::new();

        for fv in &free_vars {
            if let Some(outer_entry) = lookup_entry(fv, outer_scopes).cloned() {
                let cap_field_name = format!("cap_{fv}");
                let stored_ty = if let Some(ref cell_rec) = outer_entry.cell_record {
                    MirType::Record(cell_rec.clone())
                } else {
                    outer_entry.mir_ty.clone()
                };
                env_fields_def.push((cap_field_name.clone(), stored_ty.clone()));
                capture_inits.push((cap_field_name.clone(), MirExpr::Var(outer_entry.mir_name)));

                let local_cap_var = self.fresh_id(&format!("c_{fv}"));
                unpack_stmts.push(MirStmt::Let {
                    name: local_cap_var.clone(),
                    ty: stored_ty,
                    init: MirExpr::RecordGet {
                        record: Box::new(MirExpr::Var("__env".to_string())),
                        record_name: env_rec_name.clone(),
                        field: cap_field_name,
                        field_ty: if let Some(ref cell_rec) = outer_entry.cell_record {
                            MirType::Record(cell_rec.clone())
                        } else {
                            outer_entry.mir_ty.clone()
                        },
                    },
                });
                inner_scope.insert(
                    fv.clone(),
                    VarEntry {
                        mir_name: local_cap_var,
                        js_ty: outer_entry.js_ty,
                        mir_ty: outer_entry.mir_ty,
                        cell_record: outer_entry.cell_record,
                    },
                );
            }
        }

        self.records.insert(
            env_rec_name.clone(),
            RecordDef {
                name: env_rec_name.clone(),
                fields: env_fields_def,
            },
        );

        let mut inner_captured_mutated = BTreeSet::new();
        collect_captured_mutated_in_stmts(body, &mut inner_captured_mutated);

        let mut mir_params = vec![("__env".to_string(), MirType::Record(env_rec_name.clone()))];
        let mut public_param_mir = Vec::new();
        let mut public_param_js = Vec::new();
        for (pname, pty) in params {
            let mty = self.lower_type(pty)?;
            let mp_name = format!("cp_{pname}");
            mir_params.push((mp_name.clone(), mty.clone()));
            public_param_mir.push(mty.clone());
            public_param_js.push(pty.clone());
            if inner_captured_mutated.contains(pname) {
                let cell_rec = self.ensure_cell_record(&mty);
                let cell_var = self.fresh_id(&format!("cpcell_{pname}"));
                unpack_stmts.push(MirStmt::Let {
                    name: cell_var.clone(),
                    ty: MirType::Record(cell_rec.clone()),
                    init: MirExpr::AllocRecord {
                        record_name: cell_rec.clone(),
                        fields: vec![("value".to_string(), MirExpr::Var(mp_name))],
                    },
                });
                inner_scope.insert(
                    pname.clone(),
                    VarEntry {
                        mir_name: cell_var,
                        js_ty: pty.clone(),
                        mir_ty: mty,
                        cell_record: Some(cell_rec),
                    },
                );
            } else {
                inner_scope.insert(
                    pname.clone(),
                    VarEntry {
                        mir_name: mp_name,
                        js_ty: pty.clone(),
                        mir_ty: mty,
                        cell_record: None,
                    },
                );
            }
        }

        let mut clo_scopes = vec![inner_scope];
        let body_mir = self.lower_stmt_list(body, &mut clo_scopes, &inner_captured_mutated)?;
        unpack_stmts.push(body_mir);

        let ret_mir = self.lower_type(ret_ty)?;
        if ret_mir == MirType::Unit {
            unpack_stmts.push(MirStmt::Return(MirExpr::UnitLit));
        }

        self.lifted_functions.push(MirFunction {
            name: closure_fn_name.clone(),
            params: mir_params,
            ret_ty: ret_mir.clone(),
            body: seq_from_vec(unpack_stmts),
        });

        Ok((
            MirExpr::MakeClosure {
                func_name: closure_fn_name,
                env_record: env_rec_name,
                captures: capture_inits,
                param_types: public_param_mir,
                ret_type: ret_mir,
            },
            JsType::Function {
                params: public_param_js,
                ret: Box::new(ret_ty.clone()),
            },
        ))
    }
}

fn lookup_entry<'a>(name: &str, scopes: &'a [HashMap<String, VarEntry>]) -> Option<&'a VarEntry> {
    for sc in scopes.iter().rev() {
        if let Some(e) = sc.get(name) {
            return Some(e);
        }
    }
    None
}

fn seq_from_vec(stmts: Vec<MirStmt>) -> MirStmt {
    let mut iter = stmts.into_iter().filter(|s| *s != MirStmt::Skip);
    let Some(first) = iter.next() else {
        return MirStmt::Skip;
    };
    iter.fold(first, |acc, next| {
        MirStmt::Seq(Box::new(acc), Box::new(next))
    })
}

fn collect_captured_mutated_in_stmts(stmts: &[JsStmt], out: &mut BTreeSet<String>) {
    let mut captured = BTreeSet::new();
    let mut assigned = BTreeSet::new();
    collect_closure_captures_in_stmts(stmts, &mut captured);
    collect_all_assigned_in_stmts(stmts, &mut assigned);
    for v in captured.intersection(&assigned) {
        out.insert(v.clone());
    }
}

fn collect_closure_captures_in_stmts(stmts: &[JsStmt], captured: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            JsStmt::VarDecl { init, .. } => collect_closure_captures_in_expr(init, captured),
            JsStmt::Assign { value, .. } => collect_closure_captures_in_expr(value, captured),
            JsStmt::IndexAssign {
                array,
                index,
                value,
            } => {
                collect_closure_captures_in_expr(array, captured);
                collect_closure_captures_in_expr(index, captured);
                collect_closure_captures_in_expr(value, captured);
            }
            JsStmt::MemberAssign { object, value, .. } => {
                collect_closure_captures_in_expr(object, captured);
                collect_closure_captures_in_expr(value, captured);
            }
            JsStmt::ArrayPush { array, value } => {
                collect_closure_captures_in_expr(array, captured);
                collect_closure_captures_in_expr(value, captured);
            }
            JsStmt::ConsoleLog(e) | JsStmt::ExprStmt(e) | JsStmt::Return(Some(e)) => {
                collect_closure_captures_in_expr(e, captured);
            }
            JsStmt::Block(b) => collect_closure_captures_in_stmts(b, captured),
            JsStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_closure_captures_in_expr(cond, captured);
                collect_closure_captures_in_stmts(then_branch, captured);
                collect_closure_captures_in_stmts(else_branch, captured);
            }
            JsStmt::While { cond, body } => {
                collect_closure_captures_in_expr(cond, captured);
                collect_closure_captures_in_stmts(body, captured);
            }
            JsStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                if let Some(i) = init {
                    collect_closure_captures_in_stmts(std::slice::from_ref(i), captured);
                }
                collect_closure_captures_in_expr(cond, captured);
                if let Some(st) = step {
                    collect_closure_captures_in_stmts(std::slice::from_ref(st), captured);
                }
                collect_closure_captures_in_stmts(body, captured);
            }
            JsStmt::Break | JsStmt::Continue | JsStmt::Return(None) => {}
        }
    }
}

fn collect_closure_captures_in_expr(expr: &JsExpr, captured: &mut BTreeSet<String>) {
    match expr {
        JsExpr::ArrowFn { params, body, .. } => {
            let pbound: BTreeSet<String> = params.iter().map(|(n, _)| n.clone()).collect();
            collect_free_vars_in_stmts(body, &pbound, captured);
            collect_closure_captures_in_stmts(body, captured);
        }
        JsExpr::Unary { expr: inner, .. } => collect_closure_captures_in_expr(inner, captured),
        JsExpr::Binary { lhs, rhs, .. } => {
            collect_closure_captures_in_expr(lhs, captured);
            collect_closure_captures_in_expr(rhs, captured);
        }
        JsExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_closure_captures_in_expr(cond, captured);
            collect_closure_captures_in_expr(then_e, captured);
            collect_closure_captures_in_expr(else_e, captured);
        }
        JsExpr::Call { callee, args } => {
            collect_closure_captures_in_expr(callee, captured);
            for a in args {
                collect_closure_captures_in_expr(a, captured);
            }
        }
        JsExpr::ArrayLit(elems) => {
            for e in elems {
                collect_closure_captures_in_expr(e, captured);
            }
        }
        JsExpr::RecordLit(fields) => {
            for (_, e) in fields {
                collect_closure_captures_in_expr(e, captured);
            }
        }
        JsExpr::Index { array, index } => {
            collect_closure_captures_in_expr(array, captured);
            collect_closure_captures_in_expr(index, captured);
        }
        JsExpr::Member { object, .. } => collect_closure_captures_in_expr(object, captured),
        JsExpr::Num(_) | JsExpr::Bool(_) | JsExpr::Str(_) | JsExpr::Ident(_) => {}
    }
}

fn collect_all_assigned_in_stmts(stmts: &[JsStmt], assigned: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            JsStmt::VarDecl { init, .. } => collect_all_assigned_in_expr(init, assigned),
            JsStmt::Assign { name, value } => {
                assigned.insert(name.clone());
                collect_all_assigned_in_expr(value, assigned);
            }
            JsStmt::IndexAssign {
                array,
                index,
                value,
            } => {
                collect_all_assigned_in_expr(array, assigned);
                collect_all_assigned_in_expr(index, assigned);
                collect_all_assigned_in_expr(value, assigned);
            }
            JsStmt::MemberAssign { object, value, .. } => {
                collect_all_assigned_in_expr(object, assigned);
                collect_all_assigned_in_expr(value, assigned);
            }
            JsStmt::ArrayPush { array, value } => {
                collect_all_assigned_in_expr(array, assigned);
                collect_all_assigned_in_expr(value, assigned);
            }
            JsStmt::ConsoleLog(e) | JsStmt::ExprStmt(e) | JsStmt::Return(Some(e)) => {
                collect_all_assigned_in_expr(e, assigned);
            }
            JsStmt::Block(b) => collect_all_assigned_in_stmts(b, assigned),
            JsStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_all_assigned_in_expr(cond, assigned);
                collect_all_assigned_in_stmts(then_branch, assigned);
                collect_all_assigned_in_stmts(else_branch, assigned);
            }
            JsStmt::While { cond, body } => {
                collect_all_assigned_in_expr(cond, assigned);
                collect_all_assigned_in_stmts(body, assigned);
            }
            JsStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                if let Some(i) = init {
                    collect_all_assigned_in_stmts(std::slice::from_ref(i), assigned);
                }
                collect_all_assigned_in_expr(cond, assigned);
                if let Some(st) = step {
                    collect_all_assigned_in_stmts(std::slice::from_ref(st), assigned);
                }
                collect_all_assigned_in_stmts(body, assigned);
            }
            JsStmt::Break | JsStmt::Continue | JsStmt::Return(None) => {}
        }
    }
}

fn collect_all_assigned_in_expr(expr: &JsExpr, assigned: &mut BTreeSet<String>) {
    match expr {
        JsExpr::ArrowFn { body, .. } => collect_all_assigned_in_stmts(body, assigned),
        JsExpr::Unary { expr: inner, .. } => collect_all_assigned_in_expr(inner, assigned),
        JsExpr::Binary { lhs, rhs, .. } => {
            collect_all_assigned_in_expr(lhs, assigned);
            collect_all_assigned_in_expr(rhs, assigned);
        }
        JsExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_all_assigned_in_expr(cond, assigned);
            collect_all_assigned_in_expr(then_e, assigned);
            collect_all_assigned_in_expr(else_e, assigned);
        }
        JsExpr::Call { callee, args } => {
            collect_all_assigned_in_expr(callee, assigned);
            for a in args {
                collect_all_assigned_in_expr(a, assigned);
            }
        }
        JsExpr::ArrayLit(elems) => {
            for e in elems {
                collect_all_assigned_in_expr(e, assigned);
            }
        }
        JsExpr::RecordLit(fields) => {
            for (_, e) in fields {
                collect_all_assigned_in_expr(e, assigned);
            }
        }
        JsExpr::Index { array, index } => {
            collect_all_assigned_in_expr(array, assigned);
            collect_all_assigned_in_expr(index, assigned);
        }
        JsExpr::Member { object, .. } => collect_all_assigned_in_expr(object, assigned),
        JsExpr::Num(_) | JsExpr::Bool(_) | JsExpr::Str(_) | JsExpr::Ident(_) => {}
    }
}

fn collect_free_vars_in_stmts(
    stmts: &[JsStmt],
    bound: &BTreeSet<String>,
    free: &mut BTreeSet<String>,
) {
    let mut local_bound = bound.clone();
    for s in stmts {
        match s {
            JsStmt::VarDecl { name, init, .. } => {
                collect_free_vars_in_expr(init, &local_bound, free);
                local_bound.insert(name.clone());
            }
            JsStmt::Assign { name, value } => {
                if !local_bound.contains(name) {
                    free.insert(name.clone());
                }
                collect_free_vars_in_expr(value, &local_bound, free);
            }
            JsStmt::IndexAssign {
                array,
                index,
                value,
            } => {
                collect_free_vars_in_expr(array, &local_bound, free);
                collect_free_vars_in_expr(index, &local_bound, free);
                collect_free_vars_in_expr(value, &local_bound, free);
            }
            JsStmt::MemberAssign { object, value, .. } => {
                collect_free_vars_in_expr(object, &local_bound, free);
                collect_free_vars_in_expr(value, &local_bound, free);
            }
            JsStmt::ArrayPush { array, value } => {
                collect_free_vars_in_expr(array, &local_bound, free);
                collect_free_vars_in_expr(value, &local_bound, free);
            }
            JsStmt::ConsoleLog(e) | JsStmt::ExprStmt(e) | JsStmt::Return(Some(e)) => {
                collect_free_vars_in_expr(e, &local_bound, free);
            }
            JsStmt::Block(b) => collect_free_vars_in_stmts(b, &local_bound, free),
            JsStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_free_vars_in_expr(cond, &local_bound, free);
                collect_free_vars_in_stmts(then_branch, &local_bound, free);
                collect_free_vars_in_stmts(else_branch, &local_bound, free);
            }
            JsStmt::While { cond, body } => {
                collect_free_vars_in_expr(cond, &local_bound, free);
                collect_free_vars_in_stmts(body, &local_bound, free);
            }
            JsStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                let mut for_bound = local_bound.clone();
                if let Some(JsStmt::VarDecl { name, init: ie, .. }) = init.as_deref() {
                    collect_free_vars_in_expr(ie, &for_bound, free);
                    for_bound.insert(name.clone());
                } else if let Some(init_s) = init {
                    collect_free_vars_in_stmts(std::slice::from_ref(init_s), &for_bound, free);
                }
                collect_free_vars_in_expr(cond, &for_bound, free);
                if let Some(st) = step {
                    collect_free_vars_in_stmts(std::slice::from_ref(st), &for_bound, free);
                }
                collect_free_vars_in_stmts(body, &for_bound, free);
            }
            JsStmt::Break | JsStmt::Continue | JsStmt::Return(None) => {}
        }
    }
}

fn collect_free_vars_in_expr(expr: &JsExpr, bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    match expr {
        JsExpr::Ident(name) => {
            if !bound.contains(name) {
                free.insert(name.clone());
            }
        }
        JsExpr::Unary { expr: inner, .. } => collect_free_vars_in_expr(inner, bound, free),
        JsExpr::Binary { lhs, rhs, .. } => {
            collect_free_vars_in_expr(lhs, bound, free);
            collect_free_vars_in_expr(rhs, bound, free);
        }
        JsExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_free_vars_in_expr(cond, bound, free);
            collect_free_vars_in_expr(then_e, bound, free);
            collect_free_vars_in_expr(else_e, bound, free);
        }
        JsExpr::Call { callee, args } => {
            collect_free_vars_in_expr(callee, bound, free);
            for a in args {
                collect_free_vars_in_expr(a, bound, free);
            }
        }
        JsExpr::ArrayLit(elems) => {
            for e in elems {
                collect_free_vars_in_expr(e, bound, free);
            }
        }
        JsExpr::RecordLit(fields) => {
            for (_, e) in fields {
                collect_free_vars_in_expr(e, bound, free);
            }
        }
        JsExpr::Index { array, index } => {
            collect_free_vars_in_expr(array, bound, free);
            collect_free_vars_in_expr(index, bound, free);
        }
        JsExpr::Member { object, .. } => collect_free_vars_in_expr(object, bound, free),
        JsExpr::ArrowFn { params, body, .. } => {
            let mut inner_bound = bound.clone();
            for (pn, _) in params {
                inner_bound.insert(pn.clone());
            }
            collect_free_vars_in_stmts(body, &inner_bound, free);
        }
        JsExpr::Num(_) | JsExpr::Bool(_) | JsExpr::Str(_) => {}
    }
}
