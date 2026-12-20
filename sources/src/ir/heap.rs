//! Monotonic `BlockId` heap model (Rattle `Memory.antt` style) and mark-compact garbage
//! collector with runtime reachable-graph isomorphism verification (CertiGC style).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Runtime value in `JS-MIR` execution.
#[derive(Debug, Clone)]
pub enum RuntimeVal {
    /// IEEE-754 double.
    Num(f64),
    /// Boolean.
    Bool(bool),
    /// Immutable string.
    Str(String),
    /// Unit `()`.
    Unit,
    /// Monotonic heap `BlockId` pointer.
    Ptr(u64),
}

impl RuntimeVal {
    /// Structural value comparison for strict equality (`===`), following ECMA-262:
    /// `-0.0 === +0.0` is `true`, `NaN === NaN` is `false`, heap objects compare by pointer identity.
    pub fn js_strict_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Num(a), Self::Num(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Unit, Self::Unit) => true,
            (Self::Ptr(a), Self::Ptr(b)) => a == b,
            _ => false,
        }
    }
}

/// Heap-allocated object variants.
#[derive(Debug, Clone)]
pub enum HeapObj {
    /// Homogeneous dynamic array.
    Array(Vec<RuntimeVal>),
    /// Typed record / capture environment / mutable cell.
    Record {
        /// Record type name.
        record_name: String,
        /// Field values.
        fields: BTreeMap<String, RuntimeVal>,
    },
    /// First-class closure `{ func_name, env_ptr }`.
    Closure {
        /// Closed top-level function name.
        func_name: String,
        /// Heap `BlockId` of the capture record.
        env_ptr: u64,
    },
}

/// Summary statistics from a garbage-collection cycle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GcStats {
    /// Live blocks before collection.
    pub blocks_before: usize,
    /// Live blocks retained after collection.
    pub blocks_after: usize,
    /// Unreachable blocks reclaimed.
    pub reclaimed: usize,
}

/// Monotonic `BlockId` arena heap: `next_id` strictly increases on every allocation and
/// reclaimed IDs are NEVER reused, turning any hypothetical dangling pointer into an immediate
/// deterministic trap rather than silent aliasing UB.
#[derive(Debug, Clone)]
pub struct Heap {
    next_id: u64,
    blocks: BTreeMap<u64, HeapObj>,
}

impl Default for Heap {
    fn default() -> Self {
        Self::new(1)
    }
}

impl Heap {
    /// Create an empty heap starting monotonic `BlockId`s at `initial_id.max(1)`.
    pub fn new(initial_id: u64) -> Self {
        Self {
            next_id: initial_id.max(1),
            blocks: BTreeMap::new(),
        }
    }

    /// Fallibly allocate a new heap object with a fresh monotonic `BlockId`, returning `None`
    /// if `next_id + stride` would overflow `u64::MAX` (never saturating or aliasing `u64::MAX`!).
    pub fn try_alloc_with_stride(&mut self, obj: HeapObj, stride: u64) -> Option<u64> {
        let id = self.next_id;
        let next = self.next_id.checked_add(stride.max(1))?;
        self.next_id = next;
        self.blocks.insert(id, obj);
        Some(id)
    }

    /// Allocate a new heap object with a fresh monotonic `BlockId` (panicking only on `u64::MAX` exhaustion).
    pub fn alloc_with_stride(&mut self, obj: HeapObj, stride: u64) -> u64 {
        self.try_alloc_with_stride(obj, stride)
            .expect("BlockId 64-bit address space exhausted")
    }

    /// Allocate a new heap object with unit stride.
    pub fn alloc(&mut self, obj: HeapObj) -> u64 {
        self.alloc_with_stride(obj, 1)
    }

    /// Borrow a live heap object by `BlockId`.
    pub fn get(&self, id: u64) -> Option<&HeapObj> {
        self.blocks.get(&id)
    }

    /// Mutably borrow a live heap object by `BlockId`.
    pub fn get_mut(&mut self, id: u64) -> Option<&mut HeapObj> {
        self.blocks.get_mut(&id)
    }

    /// Number of currently live heap blocks.
    pub fn live_count(&self) -> usize {
        self.blocks.len()
    }

    /// Compute all `BlockId`s transitively reachable from `roots`.
    pub fn reachable_from(&self, roots: &[u64]) -> BTreeSet<u64> {
        let mut visited = BTreeSet::new();
        let mut queue: VecDeque<u64> = roots.iter().copied().collect();
        while let Some(id) = queue.pop_front() {
            if !self.blocks.contains_key(&id) || !visited.insert(id) {
                continue;
            }
            if let Some(obj) = self.blocks.get(&id) {
                match obj {
                    HeapObj::Array(elems) => {
                        for v in elems {
                            if let RuntimeVal::Ptr(child) = v {
                                queue.push_back(*child);
                            }
                        }
                    }
                    HeapObj::Record { fields, .. } => {
                        for v in fields.values() {
                            if let RuntimeVal::Ptr(child) = v {
                                queue.push_back(*child);
                            }
                        }
                    }
                    HeapObj::Closure { env_ptr, .. } => {
                        queue.push_back(*env_ptr);
                    }
                }
            }
        }
        visited
    }

    /// Mark-sweep garbage collection retaining only blocks reachable from `roots` (while keeping
    /// `next_id` monotonic so freed IDs are never reissued).
    pub fn collect_garbage(&mut self, roots: &[u64]) -> GcStats {
        let before = self.blocks.len();
        let reachable = self.reachable_from(roots);
        self.blocks.retain(|id, _| reachable.contains(id));
        let after = self.blocks.len();
        GcStats {
            blocks_before: before,
            blocks_after: after,
            reclaimed: before.saturating_sub(after),
        }
    }
}

/// CertiGC-style runtime verifier checking that `after` preserves the exact root-reachable
/// labeled object graph of `before` (up to address bijection `addr_map`).
pub fn verify_gc_isomorphism(
    before: &Heap,
    after: &Heap,
    roots_before: &[u64],
    roots_after: &[u64],
) -> Result<(), String> {
    if roots_before.len() != roots_after.len() {
        return Err("Root vector length mismatch across GC".to_string());
    }
    if after.next_id < before.next_id {
        return Err(format!(
            "GC violated monotonic BlockId invariant: after.next_id ({}) < before.next_id ({})",
            after.next_id, before.next_id
        ));
    }
    let mut fwd: BTreeMap<u64, u64> = BTreeMap::new();
    let mut rev: BTreeMap<u64, u64> = BTreeMap::new();
    let mut queue: VecDeque<(u64, u64)> = roots_before
        .iter()
        .copied()
        .zip(roots_after.iter().copied())
        .collect();

    while let Some((b_id, a_id)) = queue.pop_front() {
        if let Some(&existing_a) = fwd.get(&b_id) {
            if existing_a != a_id {
                return Err(format!(
                    "Non-functional forward map at block {b_id}: {existing_a} vs {a_id}"
                ));
            }
            continue;
        }
        if let Some(&existing_b) = rev.get(&a_id) {
            if existing_b != b_id {
                return Err(format!(
                    "Non-injective reverse map at block {a_id}: {existing_b} vs {b_id}"
                ));
            }
        }
        fwd.insert(b_id, a_id);
        rev.insert(a_id, b_id);

        let obj_b = before
            .get(b_id)
            .ok_or_else(|| format!("Reachable block {b_id} missing in pre-GC heap"))?;
        let obj_a = after
            .get(a_id)
            .ok_or_else(|| format!("Reachable block {a_id} missing in post-GC heap"))?;
        if b_id >= before.next_id {
            return Err(format!(
                "Pre-GC block {b_id} violates arena bound next_id={}",
                before.next_id
            ));
        }
        if a_id >= after.next_id {
            return Err(format!(
                "Post-GC block {a_id} violates arena bound next_id={}",
                after.next_id
            ));
        }

        match (obj_b, obj_a) {
            (HeapObj::Array(eb), HeapObj::Array(ea)) => {
                if eb.len() != ea.len() {
                    return Err("Array length changed across GC".to_string());
                }
                for (vb, va) in eb.iter().zip(ea.iter()) {
                    check_val_pair(vb, va, &mut queue)?;
                }
            }
            (
                HeapObj::Record {
                    record_name: nb,
                    fields: fb,
                },
                HeapObj::Record {
                    record_name: na,
                    fields: fa,
                },
            ) => {
                if nb != na || fb.len() != fa.len() {
                    return Err(format!("Record schema mismatch across GC: {nb} vs {na}"));
                }
                for ((kb, vb), (ka, va)) in fb.iter().zip(fa.iter()) {
                    if kb != ka {
                        return Err(format!("Record field key mismatch: {kb} vs {ka}"));
                    }
                    check_val_pair(vb, va, &mut queue)?;
                }
            }
            (
                HeapObj::Closure {
                    func_name: fnb,
                    env_ptr: epb,
                },
                HeapObj::Closure {
                    func_name: fna,
                    env_ptr: epa,
                },
            ) => {
                if fnb != fna {
                    return Err(format!("Closure target mismatch across GC: {fnb} vs {fna}"));
                }
                queue.push_back((*epb, *epa));
            }
            _ => return Err("Heap object variant changed across GC".to_string()),
        }
    }

    if after.live_count() != rev.len() {
        return Err(format!(
            "Post-GC heap retained {} unreachable garbage block(s) (live={}, reachable={})",
            after.live_count().saturating_sub(rev.len()),
            after.live_count(),
            rev.len()
        ));
    }

    Ok(())
}

fn check_val_pair(
    vb: &RuntimeVal,
    va: &RuntimeVal,
    queue: &mut VecDeque<(u64, u64)>,
) -> Result<(), String> {
    match (vb, va) {
        (RuntimeVal::Num(a), RuntimeVal::Num(b))
            if (a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits() =>
        {
            Ok(())
        }
        (RuntimeVal::Bool(a), RuntimeVal::Bool(b)) if a == b => Ok(()),
        (RuntimeVal::Str(a), RuntimeVal::Str(b)) if a == b => Ok(()),
        (RuntimeVal::Unit, RuntimeVal::Unit) => Ok(()),
        (RuntimeVal::Ptr(pb), RuntimeVal::Ptr(pa)) => {
            queue.push_back((*pb, *pa));
            Ok(())
        }
        _ => Err(format!("Scalar value mismatch across GC: {vb:?} vs {va:?}")),
    }
}
