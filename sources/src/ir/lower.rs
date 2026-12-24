//! Lowering from Typed JavaScript AST to Structured `JS-MIR` with alpha-renaming,
//! mutable upvalue cell boxing, and full closure conversion.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::frontend::ast::{
    JsBinOp, JsExpr, JsFunction, JsProgram, JsStmt, JsType, JsUnOp, TypeAlias,
};
use crate::frontend::typecheck::{
    canonicalize_record_type, canonicalize_type_aliases_fixed_point, expr_has_untyped_empty_array,
    expr_needs_peer_hint, types_compatible,
};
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

#[derive(Clone)]
struct LowerCtx<'a> {
    prog: &'a JsProgram,
    canon_aliases: Vec<TypeAlias>,
    records: BTreeMap<String, RecordDef>,
    lifted_functions: Vec<MirFunction>,
    fn_sigs: HashMap<String, (Vec<MirType>, MirType, JsType)>,
    used_axioms: BTreeSet<String>,
    counter: usize,
}

impl<'a> LowerCtx<'a> {
    fn new(prog: &'a JsProgram) -> Self {
        let canon_aliases = canonicalize_type_aliases_fixed_point(&prog.type_aliases);
        Self {
            prog,
            canon_aliases,
            records: BTreeMap::new(),
            lifted_functions: Vec::new(),
            fn_sigs: HashMap::new(),
            used_axioms: BTreeSet::new(),
            counter: 0,
        }
    }

    fn fresh_id(&mut self, prefix: &str) -> String {
        loop {
            let id = self.counter;
            self.counter += 1;
            let cand = format!("{prefix}_{id}");
            let collides = self.records.contains_key(&cand)
                || self.fn_sigs.contains_key(&cand)
                || self.prog.type_aliases.iter().any(|a| a.name == cand)
                || self.prog.functions.iter().any(|f| f.name == cand);
            if !collides {
                return cand;
            }
        }
    }

    fn lower_all(&mut self) -> Result<MirProgram, String> {
        // Register named record aliases first (using fixed-point canonicalized aliases!)
        let aliases_snap = self.canon_aliases.clone();
        for alias in &aliases_snap {
            let _ = self.lower_type(&alias.ty)?;
        }

        // Pre-register top-level function signatures
        for f in &self.prog.functions {
            let p_tys: Result<Vec<MirType>, String> =
                f.params.iter().map(|(_, t)| self.lower_type(t)).collect();
            let ret_mir = self.lower_type(&f.ret_ty)?;
            let fn_js_ty = JsType::Function {
                params: f
                    .params
                    .iter()
                    .map(|(_, t)| canonicalize_record_type(t, &self.canon_aliases))
                    .collect(),
                ret: Box::new(canonicalize_record_type(&f.ret_ty, &self.canon_aliases)),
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

    fn lower_type(&mut self, raw_ty: &JsType) -> Result<MirType, String> {
        let canon = canonicalize_record_type(raw_ty, &self.canon_aliases);
        let ty = &canon;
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
                } else if let Some(alias_ty) = self
                    .canon_aliases
                    .iter()
                    .find(|a| types_compatible(&a.ty, ty))
                    .map(|a| a.ty.clone())
                {
                    return self.lower_type(&alias_ty);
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
            let canon_pty = canonicalize_record_type(pty, &self.canon_aliases);
            let mty = self.lower_type(&canon_pty)?;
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
                        js_ty: canon_pty,
                        mir_ty: mty,
                        cell_record: Some(cell_rec),
                    },
                );
            } else {
                scopes[0].insert(
                    pname.clone(),
                    VarEntry {
                        mir_name: raw_param,
                        js_ty: canon_pty,
                        mir_ty: mty,
                        cell_record: None,
                    },
                );
            }
        }

        let canon_fn_ret = canonicalize_record_type(&func.ret_ty, &self.canon_aliases);
        let body_stmt = self.lower_stmt_list(
            &func.body,
            &mut scopes,
            &captured_and_mutated,
            &canon_fn_ret,
        )?;
        let ret_ty = self.lower_type(&func.ret_ty)?;
        let mut full_stmts = prologue;
        full_stmts.push(body_stmt);
        let combined = seq_from_vec(full_stmts);
        let final_body = if ret_ty == MirType::Unit && !mir_stmt_definitely_returns(&combined) {
            seq_from_vec(vec![combined, MirStmt::Return(MirExpr::UnitLit)])
        } else {
            combined
        };

        Ok(MirFunction {
            name: func.name.clone(),
            params: mir_params,
            ret_ty,
            body: final_body,
        })
    }

    fn lower_stmt_list(
        &mut self,
        stmts: &[JsStmt],
        scopes: &mut Vec<HashMap<String, VarEntry>>,
        captured_mutated: &BTreeSet<String>,
        expected_ret: &JsType,
    ) -> Result<MirStmt, String> {
        let mut out = Vec::new();
        for s in stmts {
            out.push(self.lower_stmt(s, scopes, captured_mutated, expected_ret)?);
        }
        Ok(seq_from_vec(out))
    }

    fn lower_stmt(
        &mut self,
        stmt: &JsStmt,
        scopes: &mut Vec<HashMap<String, VarEntry>>,
        captured_mutated: &BTreeSet<String>,
        expected_ret: &JsType,
    ) -> Result<MirStmt, String> {
        match stmt {
            JsStmt::VarDecl { name, ty, init, .. } => {
                let canon_decl = ty
                    .as_ref()
                    .map(|t| canonicalize_record_type(t, &self.canon_aliases));
                let (mir_init, inferred_js_ty) =
                    self.lower_expr(init, canon_decl.as_ref(), scopes)?;
                let final_js_ty = canon_decl.unwrap_or_else(|| {
                    canonicalize_record_type(&inferred_js_ty, &self.canon_aliases)
                });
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
                let field_hint = match &obj_ty {
                    JsType::Record { fields, .. } => {
                        fields.iter().find(|(fk, _)| fk == field).map(|(_, ft)| ft)
                    }
                    _ => None,
                };
                let m_rec_ty = self.lower_type(&obj_ty)?;
                let rec_name = match m_rec_ty {
                    MirType::Record(n) => n,
                    other => return Err(format!("Expected record in MemberAssign, got {other:?}")),
                };
                let (m_val, _) = self.lower_expr(value, field_hint, scopes)?;
                Ok(MirStmt::RecordSet {
                    record: m_obj,
                    record_name: rec_name,
                    field: field.clone(),
                    value: m_val,
                })
            }
            JsStmt::ArrayPush { array, value } => {
                let (m_arr, arr_ty) = self.lower_expr(array, None, scopes)?;
                if let JsType::Array(inner) = &arr_ty {
                    let (m_val, _) = self.lower_expr(value, Some(inner.as_ref()), scopes)?;
                    Ok(MirStmt::ArrayPush {
                        array: m_arr,
                        value: m_val,
                    })
                } else {
                    // Single-pass lowering reusing `m_arr` (`[R27-MED-01]`): never re-lower `array`!
                    let canon_rec_js = canonicalize_record_type(&arr_ty, &self.canon_aliases);
                    let m_rec_ty = self.lower_type(&canon_rec_js)?;
                    let rec_name = match m_rec_ty {
                        MirType::Record(n) => n,
                        other => {
                            return Err(format!(
                                "Expected Array or Record in .push(), got {other:?}"
                            ))
                        }
                    };
                    let push_js_ty = match &canon_rec_js {
                        JsType::Record { fields, .. } => fields
                            .iter()
                            .find(|(fk, _)| fk == "push")
                            .map(|(_, ft)| ft.clone())
                            .ok_or_else(|| format!("Record '{rec_name}' has no field 'push'"))?,
                        other => return Err(format!("Expected Record type, got {other:?}")),
                    };
                    let (arg_hint, ret_js_ty) = match &push_js_ty {
                        JsType::Function { params, ret } => (params.first(), (**ret).clone()),
                        other => return Err(format!("Field 'push' is not callable: {other:?}")),
                    };
                    let push_mir_ty = self.lower_type(&push_js_ty)?;
                    let ret_mir_ty = self.lower_type(&ret_js_ty)?;
                    let (m_val, _) = self.lower_expr(value, arg_hint, scopes)?;
                    Ok(MirStmt::ExprStmt(MirExpr::CallClosure {
                        closure: Box::new(MirExpr::RecordGet {
                            record: Box::new(m_arr),
                            record_name: rec_name,
                            field: "push".to_string(),
                            field_ty: push_mir_ty,
                        }),
                        args: vec![m_val],
                        ret_type: ret_mir_ty,
                    }))
                }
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
                let s = self.lower_stmt_list(inner, scopes, captured_mutated, expected_ret)?;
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
                let mt =
                    self.lower_stmt_list(then_branch, scopes, captured_mutated, expected_ret)?;
                scopes.pop();
                scopes.push(HashMap::new());
                let me =
                    self.lower_stmt_list(else_branch, scopes, captured_mutated, expected_ret)?;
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
                let mb = self.lower_stmt_list(body, scopes, captured_mutated, expected_ret)?;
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
                // Track `(init_var, orig_cell_var, cell_rec, val_mir_ty, holder_var, holder_rec)` when
                // `for (let x = ...)` requires ECMA-262 §14.7.4.3 `CreatePerIterationEnvironment`!
                let mut per_iter_box_info: Option<(
                    String,
                    String,
                    String,
                    MirType,
                    String,
                    String,
                )> = None;
                if let Some(init_s) = init {
                    parts.push(self.lower_stmt(init_s, scopes, captured_mutated, expected_ret)?);
                    if let JsStmt::VarDecl {
                        name: init_var,
                        mutable: true,
                        ..
                    } = init_s.as_ref()
                    {
                        if let Some(entry) = lookup_entry(init_var, scopes).cloned() {
                            if let Some(cell_rec) = entry.cell_record {
                                let holder_rec =
                                    self.ensure_cell_record(&MirType::Record(cell_rec.clone()));
                                let holder_var = self.fresh_id(&format!("for_hold_{init_var}"));
                                parts.push(MirStmt::Let {
                                    name: holder_var.clone(),
                                    ty: MirType::Record(holder_rec.clone()),
                                    init: MirExpr::AllocRecord {
                                        record_name: holder_rec.clone(),
                                        fields: vec![(
                                            "value".to_string(),
                                            MirExpr::Var(entry.mir_name.clone()),
                                        )],
                                    },
                                });
                                per_iter_box_info = Some((
                                    init_var.clone(),
                                    entry.mir_name,
                                    cell_rec,
                                    entry.mir_ty,
                                    holder_var,
                                    holder_rec,
                                ));
                            }
                        }
                    }
                }

                let (mc, mstep, mbody) = if let Some((
                    init_var,
                    orig_cell_var,
                    cell_rec,
                    val_mir_ty,
                    holder_var,
                    holder_rec,
                )) = per_iter_box_info
                {
                    let holder_cur = MirExpr::RecordGet {
                        record: Box::new(MirExpr::Var(holder_var.clone())),
                        record_name: holder_rec.clone(),
                        field: "value".to_string(),
                        field_ty: MirType::Record(cell_rec.clone()),
                    };

                    // 1. Lower `cond`: if `cond` contains a closure capturing `init_var`, wrap `cond`
                    //    in a lifted 0-arg boolean IIFE binding `let cond_iter = holder.value;` so
                    //    closures in `cond` capture `MirExpr::Var(cond_iter)` (`iterEnv_k`)!
                    let mut cond_caps = BTreeSet::new();
                    collect_closure_captures_in_expr(cond, &mut cond_caps);
                    let mc_final = if cond_caps.contains(&init_var) {
                        let cond_iter_var = self.fresh_id(&format!("cond_iter_{init_var}"));
                        if let Some(top_sc) = scopes.last_mut() {
                            if let Some(ent) = top_sc.get_mut(&init_var) {
                                ent.mir_name = cond_iter_var.clone();
                            }
                        }
                        let (cond_mir, _) = self.lower_expr(cond, None, scopes)?;
                        // Pass `holder_var` and every outer free variable of `cond` as closure PARAMETERS
                        // (zero `__env` captures!) so `paste-back` Pass-2 never boxes unboxed outer locals;
                        // when `1 + free_entries.len() > 16`, pack them into a single `CondPack` record parameter
                        // so closure arity NEVER exceeds `.NET 9` `Func<...>`'s 16-parameter limit (`[R24-A-CRIT-07]`, `[R24-CRIT-C-01]`)!
                        let mut cond_free = BTreeSet::new();
                        let bound_init = BTreeSet::from([init_var.clone()]);
                        collect_free_vars_in_expr(cond, &bound_init, &mut cond_free);
                        let env_rec_name = self.fresh_id("Env_Clo");
                        let clo_fn_name = self.fresh_id("closure_fn");
                        let mut free_entries = Vec::new();
                        for fv in &cond_free {
                            if let Some(outer_ent) = lookup_entry(fv, scopes).cloned() {
                                let stored_ty = if let Some(ref cr) = outer_ent.cell_record {
                                    MirType::Record(cr.clone())
                                } else {
                                    outer_ent.mir_ty.clone()
                                };
                                free_entries.push((fv.clone(), outer_ent.mir_name, stored_ty));
                            }
                        }
                        self.records.insert(
                            env_rec_name.clone(),
                            RecordDef {
                                name: env_rec_name.clone(),
                                fields: Vec::new(),
                            },
                        );
                        let (clo_params, param_tys, call_args, hold_src_expr, cond_sub) =
                            if free_entries.len() < 16 {
                                let hold_param = self.fresh_id(&format!("p_chold_{init_var}"));
                                let mut c_params = vec![
                                    ("__env".to_string(), MirType::Record(env_rec_name.clone())),
                                    (hold_param.clone(), MirType::Record(holder_rec.clone())),
                                ];
                                let mut p_tys = vec![MirType::Record(holder_rec.clone())];
                                let mut c_args = vec![MirExpr::Var(holder_var.clone())];
                                let mut subst_map = HashMap::new();
                                for (fv, mir_nm, stored_ty) in free_entries {
                                    let fv_param = self.fresh_id(&format!("p_cfv_{fv}"));
                                    c_params.push((fv_param.clone(), stored_ty.clone()));
                                    p_tys.push(stored_ty);
                                    c_args.push(MirExpr::Var(mir_nm.clone()));
                                    subst_map.insert(mir_nm, MirExpr::Var(fv_param));
                                }
                                let c_sub = subst_mir_vars_simultaneous(&cond_mir, &subst_map);
                                (c_params, p_tys, c_args, MirExpr::Var(hold_param), c_sub)
                            } else {
                                let pack_rec = self.fresh_id("CondPack");
                                let pack_param = self.fresh_id(&format!("p_cpack_{init_var}"));
                                let mut pack_fields =
                                    vec![("hold".to_string(), MirType::Record(holder_rec.clone()))];
                                let mut pack_init =
                                    vec![("hold".to_string(), MirExpr::Var(holder_var.clone()))];
                                let mut subst_map = HashMap::new();
                                for (idx, (_, mir_nm, stored_ty)) in
                                    free_entries.into_iter().enumerate()
                                {
                                    let slot = format!("fv_{idx}");
                                    pack_fields.push((slot.clone(), stored_ty.clone()));
                                    pack_init.push((slot.clone(), MirExpr::Var(mir_nm.clone())));
                                    let get_fv = MirExpr::RecordGet {
                                        record: Box::new(MirExpr::Var(pack_param.clone())),
                                        record_name: pack_rec.clone(),
                                        field: slot,
                                        field_ty: stored_ty,
                                    };
                                    subst_map.insert(mir_nm, get_fv);
                                }
                                let c_sub = subst_mir_vars_simultaneous(&cond_mir, &subst_map);
                                self.records.insert(
                                    pack_rec.clone(),
                                    RecordDef {
                                        name: pack_rec.clone(),
                                        fields: pack_fields,
                                    },
                                );
                                let pack_ty = MirType::Record(pack_rec.clone());
                                let c_params = vec![
                                    ("__env".to_string(), MirType::Record(env_rec_name.clone())),
                                    (pack_param.clone(), pack_ty.clone()),
                                ];
                                let p_tys = vec![pack_ty];
                                let c_args = vec![MirExpr::AllocRecord {
                                    record_name: pack_rec.clone(),
                                    fields: pack_init,
                                }];
                                let hold_get = MirExpr::RecordGet {
                                    record: Box::new(MirExpr::Var(pack_param)),
                                    record_name: pack_rec,
                                    field: "hold".to_string(),
                                    field_ty: MirType::Record(holder_rec.clone()),
                                };
                                (c_params, p_tys, c_args, hold_get, c_sub)
                            };
                        let body_stmts = vec![
                            MirStmt::Let {
                                name: cond_iter_var,
                                ty: MirType::Record(cell_rec.clone()),
                                init: MirExpr::RecordGet {
                                    record: Box::new(hold_src_expr),
                                    record_name: holder_rec.clone(),
                                    field: "value".to_string(),
                                    field_ty: MirType::Record(cell_rec.clone()),
                                },
                            },
                            MirStmt::Return(cond_sub),
                        ];
                        self.lifted_functions.push(MirFunction {
                            name: clo_fn_name.clone(),
                            params: clo_params,
                            ret_ty: MirType::Bool,
                            body: seq_from_vec(body_stmts),
                        });
                        MirExpr::CallClosure {
                            closure: Box::new(MirExpr::MakeClosure {
                                func_name: clo_fn_name,
                                env_record: env_rec_name,
                                captures: Vec::new(),
                                param_types: param_tys,
                                ret_type: MirType::Bool,
                            }),
                            args: call_args,
                            ret_type: MirType::Bool,
                        }
                    } else {
                        if let Some(top_sc) = scopes.last_mut() {
                            if let Some(ent) = top_sc.get_mut(&init_var) {
                                ent.mir_name = orig_cell_var.clone();
                            }
                        }
                        let (raw_mc, _) = self.lower_expr(cond, None, scopes)?;
                        subst_mir_var_expr(&raw_mc, &orig_cell_var, &holder_cur)
                    };

                    // 2. Lower `step`: `rebox_stmt` allocates `iterEnv_{k+1}` FIRST (ECMA-262 §14.7.4.4 Step 3.e)!
                    let rebox_stmt = MirStmt::RecordSet {
                        record: MirExpr::Var(holder_var),
                        record_name: holder_rec,
                        field: "value".to_string(),
                        value: MirExpr::AllocRecord {
                            record_name: cell_rec.clone(),
                            fields: vec![(
                                "value".to_string(),
                                MirExpr::RecordGet {
                                    record: Box::new(holder_cur.clone()),
                                    record_name: cell_rec.clone(),
                                    field: "value".to_string(),
                                    field_ty: val_mir_ty,
                                },
                            )],
                        },
                    };
                    let step_combined = match step {
                        None => Some(Box::new(rebox_stmt)),
                        Some(st_js) => {
                            let mut step_caps = BTreeSet::new();
                            collect_closure_captures_in_stmts(
                                std::slice::from_ref(st_js),
                                &mut step_caps,
                            );
                            if step_caps.contains(&init_var) {
                                let step_iter_var = self.fresh_id(&format!("step_iter_{init_var}"));
                                if let Some(top_sc) = scopes.last_mut() {
                                    if let Some(ent) = top_sc.get_mut(&init_var) {
                                        ent.mir_name = step_iter_var.clone();
                                    }
                                }
                                let ust =
                                    self.lower_stmt(st_js, scopes, captured_mutated, expected_ret)?;
                                let bind_step = MirStmt::Let {
                                    name: step_iter_var,
                                    ty: MirType::Record(cell_rec.clone()),
                                    init: holder_cur.clone(),
                                };
                                Some(Box::new(seq_from_vec(vec![rebox_stmt, bind_step, ust])))
                            } else {
                                if let Some(top_sc) = scopes.last_mut() {
                                    if let Some(ent) = top_sc.get_mut(&init_var) {
                                        ent.mir_name = orig_cell_var.clone();
                                    }
                                }
                                let ust =
                                    self.lower_stmt(st_js, scopes, captured_mutated, expected_ret)?;
                                let ust_sub = subst_mir_var_stmt(&ust, &orig_cell_var, &holder_cur);
                                Some(Box::new(seq_from_vec(vec![rebox_stmt, ust_sub])))
                            }
                        }
                    };

                    // 3. Lower `body` with a fresh unmutated `let iter_cell = holder.value;` at the top!
                    let iter_cell_var = self.fresh_id(&format!("iter_{init_var}"));
                    if let Some(top_sc) = scopes.last_mut() {
                        if let Some(ent) = top_sc.get_mut(&init_var) {
                            ent.mir_name = iter_cell_var.clone();
                        }
                    }
                    let raw_body =
                        self.lower_stmt_list(body, scopes, captured_mutated, expected_ret)?;
                    let bind_iter = MirStmt::Let {
                        name: iter_cell_var,
                        ty: MirType::Record(cell_rec),
                        init: holder_cur,
                    };
                    (
                        mc_final,
                        step_combined,
                        seq_from_vec(vec![bind_iter, raw_body]),
                    )
                } else {
                    let (raw_mc, _) = self.lower_expr(cond, None, scopes)?;
                    let raw_user_step = match step {
                        Some(st) => Some(Box::new(self.lower_stmt(
                            st,
                            scopes,
                            captured_mutated,
                            expected_ret,
                        )?)),
                        None => None,
                    };
                    let raw_body =
                        self.lower_stmt_list(body, scopes, captured_mutated, expected_ret)?;
                    (raw_mc, raw_user_step, raw_body)
                };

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
                let (me, _) = self.lower_expr(e, Some(expected_ret), scopes)?;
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
                } else if name == "NaN" {
                    Ok((MirExpr::NumLit(f64::NAN), JsType::Number))
                } else if name == "Infinity" {
                    Ok((MirExpr::NumLit(f64::INFINITY), JsType::Number))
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
                let (ml, lty, mr) = if matches!(op, JsBinOp::StrictEq | JsBinOp::StrictNe) {
                    // `[R34-A-HIGH-02]` & `[R34-B-CRIT-04]`: Synchronize peer-hint resolution with
                    // `typecheck.rs` while preserving strict left-to-right `lhs`-then-`rhs` lowering!
                    let lhs_needs_hint = (expr_needs_peer_hint(lhs) && !expr_needs_peer_hint(rhs))
                        || (expr_has_untyped_empty_array(lhs)
                            && !expr_has_untyped_empty_array(rhs));
                    if lhs_needs_hint {
                        let (_, rty) = self.clone().lower_expr(rhs, None, scopes)?;
                        let (ml, lty) = self.lower_expr(lhs, Some(&rty), scopes)?;
                        let (mr, _) = self.lower_expr(rhs, Some(&lty), scopes)?;
                        (ml, lty, mr)
                    } else {
                        let saved = self.clone();
                        let fwd_try = self.lower_expr(lhs, None, scopes).and_then(|(ml, lty)| {
                            let (mr, rty) = self.lower_expr(rhs, Some(&lty), scopes)?;
                            if types_compatible(&lty, &rty) {
                                Ok((ml, lty, mr))
                            } else {
                                Err("PeerHintFallback".to_string())
                            }
                        });
                        if let Ok(triple) = fwd_try {
                            triple
                        } else {
                            *self = saved;
                            let (_, rty) = self.clone().lower_expr(rhs, None, scopes)?;
                            let (ml, lty) = self.lower_expr(lhs, Some(&rty), scopes)?;
                            let (mr, _) = self.lower_expr(rhs, Some(&lty), scopes)?;
                            (ml, lty, mr)
                        }
                    }
                } else {
                    let (ml, lty) = self.lower_expr(lhs, None, scopes)?;
                    let (mr, _) = self.lower_expr(rhs, None, scopes)?;
                    (ml, lty, mr)
                };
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
                let (mt, tty, me) = if let Some(h) = hint {
                    let (mt, tty) = self.lower_expr(then_e, Some(h), scopes)?;
                    let (me, _) = self.lower_expr(else_e, Some(h), scopes)?;
                    (mt, tty, me)
                } else {
                    let then_needs_peer = (expr_needs_peer_hint(then_e)
                        && !expr_needs_peer_hint(else_e))
                        || (expr_has_untyped_empty_array(then_e)
                            && !expr_has_untyped_empty_array(else_e));
                    if then_needs_peer {
                        let (_, ety) = self.clone().lower_expr(else_e, None, scopes)?;
                        let (mt, tty) = self.lower_expr(then_e, Some(&ety), scopes)?;
                        let (me, _) = self.lower_expr(else_e, Some(&tty), scopes)?;
                        (mt, tty, me)
                    } else {
                        let saved = self.clone();
                        if let Ok((mt, tty)) = self.lower_expr(then_e, None, scopes) {
                            let (me, _) = self.lower_expr(else_e, Some(&tty), scopes)?;
                            (mt, tty, me)
                        } else {
                            *self = saved;
                            let (_, ety) = self.clone().lower_expr(else_e, None, scopes)?;
                            let (mt, tty) = self.lower_expr(then_e, Some(&ety), scopes)?;
                            let (me, _) = self.lower_expr(else_e, Some(&tty), scopes)?;
                            (mt, tty, me)
                        }
                    }
                };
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
                            let (param_js_tys, ret_js_ty) = match fn_js_ty {
                                JsType::Function { params, ret } => (params, *ret),
                                _ => (Vec::new(), JsType::Void),
                            };
                            let mut m_args = Vec::new();
                            for (idx, a) in args.iter().enumerate() {
                                m_args.push(self.lower_expr(a, param_js_tys.get(idx), scopes)?.0);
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
                let (param_js_tys, ret_js_ty) = match clo_ty {
                    JsType::Function { params, ret } => (params, *ret),
                    other => return Err(format!("Expected function type in call, got {other:?}")),
                };
                let ret_mir = self.lower_type(&ret_js_ty)?;
                let mut m_args = Vec::new();
                for (idx, a) in args.iter().enumerate() {
                    m_args.push(self.lower_expr(a, param_js_tys.get(idx), scopes)?.0);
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
                let elem_js_ty = if let Some(JsType::Array(t)) = hint {
                    (**t).clone()
                } else {
                    if elems.is_empty() {
                        return Err(
                            "Empty array literal '[]' requires an explicit Array<T> type hint"
                                .to_string(),
                        );
                    }
                    let seed_idx = elems
                        .iter()
                        .position(|el| !expr_needs_peer_hint(el))
                        .or_else(|| {
                            elems
                                .iter()
                                .position(|el| !expr_has_untyped_empty_array(el))
                        })
                        .unwrap_or(0);
                    self.clone().lower_expr(&elems[seed_idx], None, scopes)?.1
                };
                for el in elems {
                    let (me, _) = self.lower_expr(el, Some(&elem_js_ty), scopes)?;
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
                    let f_hint = match hint {
                        Some(JsType::Record {
                            fields: h_fields, ..
                        }) => h_fields
                            .iter()
                            .find(|(hk, _)| hk == fname)
                            .map(|(_, ht)| ht),
                        _ => None,
                    };
                    let (me, fty) = self.lower_expr(fexpr, f_hint, scopes)?;
                    m_fields.push((fname.clone(), me));
                    js_fields.push((fname.clone(), fty));
                }
                let anon_rec_js_ty = JsType::Record {
                    name: None,
                    fields: js_fields
                        .into_iter()
                        .map(|(k, t)| (k, canonicalize_record_type(&t, &self.canon_aliases)))
                        .collect(),
                };
                let canon_hint = hint.map(|h| canonicalize_record_type(h, &self.canon_aliases));
                let effective_rec_js_ty = match &canon_hint {
                    Some(h @ JsType::Record { name: Some(_), .. })
                        if types_compatible(h, &anon_rec_js_ty) =>
                    {
                        h.clone()
                    }
                    _ => canonicalize_record_type(&anon_rec_js_ty, &self.canon_aliases),
                };
                let rec_mir = self.lower_type(&effective_rec_js_ty)?;
                let rec_name = match rec_mir {
                    MirType::Record(n) => n,
                    _ => unreachable!(),
                };
                // Reorder `m_fields` to match canonical `RecordDef` field declaration order,
                // preserving ECMA-262 §13.2.5.5 left-to-right property evaluation order whenever
                // fields are out of schema order and any field expression is impure/trapping!
                let schema_fields = self.records.get(&rec_name).unwrap().fields.clone();
                let already_in_schema_order = m_fields.len() == schema_fields.len()
                    && m_fields
                        .iter()
                        .zip(schema_fields.iter())
                        .all(|((k1, _), (k2, _))| k1 == k2);
                let all_pure = m_fields
                    .iter()
                    .all(|(_, e)| crate::opt::is_pure_and_trap_free(e));

                if already_in_schema_order || all_pure {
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
                        effective_rec_js_ty,
                    ))
                } else {
                    let ord_rec = self.fresh_id("RecOrd");
                    let ord_fn = self.fresh_id("rec_ord_fn");
                    let mut ord_rec_fields = Vec::with_capacity(m_fields.len());
                    let mut ord_init_fields = Vec::with_capacity(m_fields.len());
                    let mut src_slot_for_field = HashMap::new();
                    for (idx, (fname, me)) in m_fields.into_iter().enumerate() {
                        let (_, f_mty) = schema_fields
                            .iter()
                            .find(|(k, _)| k == &fname)
                            .cloned()
                            .ok_or_else(|| {
                            format!("Missing field '{fname}' in record '{rec_name}'")
                        })?;
                        let slot = format!("s_{idx}");
                        src_slot_for_field.insert(fname, (slot.clone(), f_mty.clone()));
                        ord_rec_fields.push((slot.clone(), f_mty));
                        ord_init_fields.push((slot, me));
                    }
                    self.records.insert(
                        ord_rec.clone(),
                        RecordDef {
                            name: ord_rec.clone(),
                            fields: ord_rec_fields,
                        },
                    );
                    let mut reordered_gets = Vec::with_capacity(schema_fields.len());
                    for (sf_name, _) in &schema_fields {
                        let (slot, f_mty) = src_slot_for_field.get(sf_name).cloned().unwrap();
                        reordered_gets.push((
                            sf_name.clone(),
                            MirExpr::RecordGet {
                                record: Box::new(MirExpr::Var("p_src".to_string())),
                                record_name: ord_rec.clone(),
                                field: slot,
                                field_ty: f_mty,
                            },
                        ));
                    }
                    self.lifted_functions.push(MirFunction {
                        name: ord_fn.clone(),
                        params: vec![("p_src".to_string(), MirType::Record(ord_rec.clone()))],
                        ret_ty: MirType::Record(rec_name.clone()),
                        body: MirStmt::Return(MirExpr::AllocRecord {
                            record_name: rec_name,
                            fields: reordered_gets,
                        }),
                    });
                    Ok((
                        MirExpr::Call {
                            callee: ord_fn,
                            args: vec![MirExpr::AllocRecord {
                                record_name: ord_rec,
                                fields: ord_init_fields,
                            }],
                        },
                        effective_rec_js_ty,
                    ))
                }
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
            let canon_pty = canonicalize_record_type(pty, &self.canon_aliases);
            let mty = self.lower_type(&canon_pty)?;
            let mp_name = format!("cp_{pname}");
            mir_params.push((mp_name.clone(), mty.clone()));
            public_param_mir.push(mty.clone());
            public_param_js.push(canon_pty.clone());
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
                        js_ty: canon_pty,
                        mir_ty: mty,
                        cell_record: Some(cell_rec),
                    },
                );
            } else {
                inner_scope.insert(
                    pname.clone(),
                    VarEntry {
                        mir_name: mp_name,
                        js_ty: canon_pty,
                        mir_ty: mty,
                        cell_record: None,
                    },
                );
            }
        }

        let canon_ret = canonicalize_record_type(ret_ty, &self.canon_aliases);
        let mut clo_scopes = vec![inner_scope];
        let body_mir =
            self.lower_stmt_list(body, &mut clo_scopes, &inner_captured_mutated, &canon_ret)?;
        unpack_stmts.push(body_mir);

        let ret_mir = self.lower_type(&canon_ret)?;
        let combined_clo = seq_from_vec(unpack_stmts);
        let final_clo_body =
            if ret_mir == MirType::Unit && !mir_stmt_definitely_returns(&combined_clo) {
                seq_from_vec(vec![combined_clo, MirStmt::Return(MirExpr::UnitLit)])
            } else {
                combined_clo
            };

        self.lifted_functions.push(MirFunction {
            name: closure_fn_name.clone(),
            params: mir_params,
            ret_ty: ret_mir.clone(),
            body: final_clo_body,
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
                ret: Box::new(canon_ret),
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

fn mir_stmt_definitely_returns(s: &MirStmt) -> bool {
    match s {
        MirStmt::Return(_) => true,
        MirStmt::Seq(a, b) => mir_stmt_definitely_returns(a) || mir_stmt_definitely_returns(b),
        MirStmt::If { then_s, else_s, .. } => {
            mir_stmt_definitely_returns(then_s) && mir_stmt_definitely_returns(else_s)
        }
        _ => false,
    }
}

fn flatten_seq_non_skip(stmt: MirStmt, out: &mut Vec<MirStmt>) {
    match stmt {
        MirStmt::Skip => {}
        MirStmt::Seq(a, b) => {
            flatten_seq_non_skip(*a, out);
            flatten_seq_non_skip(*b, out);
        }
        other => out.push(other),
    }
}

/// Canonicalize a list of `MirStmt`s into a `Skip`-free, left-associated `MirStmt::Seq` spine.
pub fn seq_from_vec(stmts: Vec<MirStmt>) -> MirStmt {
    let mut flat = Vec::with_capacity(stmts.len());
    for s in stmts {
        flatten_seq_non_skip(s, &mut flat);
    }
    let mut iter = flat.into_iter();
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

fn subst_mir_vars_simultaneous(e: &MirExpr, map: &HashMap<String, MirExpr>) -> MirExpr {
    match e {
        MirExpr::Var(v) => map.get(v).cloned().unwrap_or_else(|| e.clone()),
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {
            e.clone()
        }
        MirExpr::Unary { op, expr } => MirExpr::Unary {
            op: *op,
            expr: Box::new(subst_mir_vars_simultaneous(expr, map)),
        },
        MirExpr::Binary { op, lhs, rhs } => MirExpr::Binary {
            op: *op,
            lhs: Box::new(subst_mir_vars_simultaneous(lhs, map)),
            rhs: Box::new(subst_mir_vars_simultaneous(rhs, map)),
        },
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => MirExpr::Ternary {
            cond: Box::new(subst_mir_vars_simultaneous(cond, map)),
            then_e: Box::new(subst_mir_vars_simultaneous(then_e, map)),
            else_e: Box::new(subst_mir_vars_simultaneous(else_e, map)),
        },
        MirExpr::Call { callee, args } => MirExpr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| subst_mir_vars_simultaneous(a, map))
                .collect(),
        },
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => MirExpr::MakeClosure {
            func_name: func_name.clone(),
            env_record: env_record.clone(),
            captures: captures
                .iter()
                .map(|(k, v)| (k.clone(), subst_mir_vars_simultaneous(v, map)))
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(subst_mir_vars_simultaneous(closure, map)),
            args: args
                .iter()
                .map(|a| subst_mir_vars_simultaneous(a, map))
                .collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems
                .iter()
                .map(|x| subst_mir_vars_simultaneous(x, map))
                .collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(subst_mir_vars_simultaneous(array, map)),
            index: Box::new(subst_mir_vars_simultaneous(index, map)),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(subst_mir_vars_simultaneous(array, map)),
        },
        MirExpr::StrLen { str_expr } => MirExpr::StrLen {
            str_expr: Box::new(subst_mir_vars_simultaneous(str_expr, map)),
        },
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_mir_vars_simultaneous(v, map)))
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(subst_mir_vars_simultaneous(record, map)),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
    }
}

fn subst_mir_var_expr(e: &MirExpr, target_var: &str, replacement: &MirExpr) -> MirExpr {
    match e {
        MirExpr::Var(v) if v == target_var => replacement.clone(),
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => e.clone(),
        MirExpr::Unary { op, expr } => MirExpr::Unary {
            op: *op,
            expr: Box::new(subst_mir_var_expr(expr, target_var, replacement)),
        },
        MirExpr::Binary { op, lhs, rhs } => MirExpr::Binary {
            op: *op,
            lhs: Box::new(subst_mir_var_expr(lhs, target_var, replacement)),
            rhs: Box::new(subst_mir_var_expr(rhs, target_var, replacement)),
        },
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => MirExpr::Ternary {
            cond: Box::new(subst_mir_var_expr(cond, target_var, replacement)),
            then_e: Box::new(subst_mir_var_expr(then_e, target_var, replacement)),
            else_e: Box::new(subst_mir_var_expr(else_e, target_var, replacement)),
        },
        MirExpr::Call { callee, args } => MirExpr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| subst_mir_var_expr(a, target_var, replacement))
                .collect(),
        },
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => MirExpr::MakeClosure {
            func_name: func_name.clone(),
            env_record: env_record.clone(),
            captures: captures
                .iter()
                .map(|(k, v)| (k.clone(), subst_mir_var_expr(v, target_var, replacement)))
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(subst_mir_var_expr(closure, target_var, replacement)),
            args: args
                .iter()
                .map(|a| subst_mir_var_expr(a, target_var, replacement))
                .collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems
                .iter()
                .map(|x| subst_mir_var_expr(x, target_var, replacement))
                .collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(subst_mir_var_expr(array, target_var, replacement)),
            index: Box::new(subst_mir_var_expr(index, target_var, replacement)),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(subst_mir_var_expr(array, target_var, replacement)),
        },
        MirExpr::StrLen { str_expr } => MirExpr::StrLen {
            str_expr: Box::new(subst_mir_var_expr(str_expr, target_var, replacement)),
        },
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_mir_var_expr(v, target_var, replacement)))
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(subst_mir_var_expr(record, target_var, replacement)),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
    }
}

fn subst_mir_var_stmt(s: &MirStmt, target_var: &str, replacement: &MirExpr) -> MirStmt {
    match s {
        MirStmt::Skip | MirStmt::Break | MirStmt::Continue => s.clone(),
        MirStmt::Let { name, ty, init } => MirStmt::Let {
            name: name.clone(),
            ty: ty.clone(),
            init: subst_mir_var_expr(init, target_var, replacement),
        },
        MirStmt::Assign { name, value } => MirStmt::Assign {
            name: name.clone(),
            value: subst_mir_var_expr(value, target_var, replacement),
        },
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => MirStmt::ArraySet {
            array: subst_mir_var_expr(array, target_var, replacement),
            index: subst_mir_var_expr(index, target_var, replacement),
            value: subst_mir_var_expr(value, target_var, replacement),
        },
        MirStmt::ArrayPush { array, value } => MirStmt::ArrayPush {
            array: subst_mir_var_expr(array, target_var, replacement),
            value: subst_mir_var_expr(value, target_var, replacement),
        },
        MirStmt::RecordSet {
            record,
            record_name,
            field,
            value,
        } => MirStmt::RecordSet {
            record: subst_mir_var_expr(record, target_var, replacement),
            record_name: record_name.clone(),
            field: field.clone(),
            value: subst_mir_var_expr(value, target_var, replacement),
        },
        MirStmt::Print { expr, ty } => MirStmt::Print {
            expr: subst_mir_var_expr(expr, target_var, replacement),
            ty: ty.clone(),
        },
        MirStmt::ExprStmt(e) => MirStmt::ExprStmt(subst_mir_var_expr(e, target_var, replacement)),
        MirStmt::Seq(a, b) => MirStmt::Seq(
            Box::new(subst_mir_var_stmt(a, target_var, replacement)),
            Box::new(subst_mir_var_stmt(b, target_var, replacement)),
        ),
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => MirStmt::If {
            cond: subst_mir_var_expr(cond, target_var, replacement),
            then_s: Box::new(subst_mir_var_stmt(then_s, target_var, replacement)),
            else_s: Box::new(subst_mir_var_stmt(else_s, target_var, replacement)),
        },
        MirStmt::While { cond, step, body } => MirStmt::While {
            cond: subst_mir_var_expr(cond, target_var, replacement),
            step: step
                .as_ref()
                .map(|st| Box::new(subst_mir_var_stmt(st, target_var, replacement))),
            body: Box::new(subst_mir_var_stmt(body, target_var, replacement)),
        },
        MirStmt::Return(e) => MirStmt::Return(subst_mir_var_expr(e, target_var, replacement)),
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
