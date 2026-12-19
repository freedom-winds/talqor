//! Closed-world strong-reference type graph `G_T` and iterative Tarjan SCC analysis.
//!
//! Implements ADR 0014 §1.3:
//! - Excludes `MirFieldStorageKind::WeakPtr` (`TAG_WEAK`) edges.
//! - Flattens `MirFieldStorageKind::InlineStruct` fields into the enclosing vertex.
//! - Places all open/dynamic cycle-capable types (`Any`, `Object`, `list[any]`,
//!   `Dict`, `Tuple`, `Closure`, `Iterator`, `Task`, `PyObject`, classes with
//!   `META_HAS_DYNAMIC_TAGS`, and classes absent from `type_layouts`) into the
//!   distinguished universal vertex `v_top` with outgoing edges `(v_top, v_top)`
//!   and `(v_top, u)` for every `u` in `V_T`.
//! - Preserves precision for closed cyclic graphs (e.g. `TowersDisk { next: TowersDisk? }`
//!   and `list[TowersDisk?]`) because one-way edges from `v_top` do not merge
//!   vertices that cannot reach `v_top` back into `SCC_ID_UNIVERSAL = 0`.
//! - Assigns deterministic `SccId` identifiers (`SCC_ID_UNIVERSAL = 0`, remaining
//!   SCCs numbered `1..=k` in canonical lexicographic order of their smallest vertex).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::hir::TyKind;
use crate::mir::low::{SccId, SCC_ID_UNIVERSAL};
use crate::mir::{MirFieldStorageKind, MirTypeLayout};
use crate::runtime::{META_HAS_DYNAMIC_TAGS, META_MAY_CYCLE};

/// Finite height-3 reachability domain `R_bot` from ADR 0014 §1.3.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReachabilityState {
    /// Unreachable or unvisited CFG edge.
    Bottom,
    /// Null, scalar, `Immortal`, or an acyclic leaf type with zero transitive
    /// strong edges to any cycle-capable vertex.
    Leaf,
    /// Runtime target belongs to a trivial (acyclic) SCC `SccId`.
    DiffScc(SccId),
    /// Runtime target belongs to a non-trivial (cycle-capable) SCC `SccId`.
    /// `MayCycle(SCC_ID_UNIVERSAL)` is top.
    MayCycle(SccId),
}

impl ReachabilityState {
    /// Commutative, associative, idempotent least upper bound `join_R`.
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, r) | (r, Self::Bottom) => r,
            (Self::Leaf, r) | (r, Self::Leaf) => r,
            (Self::DiffScc(a), Self::DiffScc(b)) if a == b => Self::DiffScc(a),
            (Self::MayCycle(a), Self::MayCycle(b)) if a == b => Self::MayCycle(a),
            _ => Self::MayCycle(SCC_ID_UNIVERSAL),
        }
    }

    pub const fn is_leaf(self) -> bool {
        matches!(self, Self::Leaf)
    }

    pub const fn is_cyclic(self) -> bool {
        matches!(self, Self::MayCycle(_))
    }

    pub const fn scc(self) -> Option<(SccId, bool)> {
        match self {
            Self::Bottom | Self::Leaf => None,
            Self::DiffScc(id) => Some((id, false)),
            Self::MayCycle(id) => Some((id, true)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum VertexKey {
    /// Ordered first so the SCC containing `v_top` always maps to `SCC_ID_UNIVERSAL = 0`.
    Universal,
    Class(String),
    Enum(String),
    List(String),
}

enum TypeTarget {
    Universal,
    Leaf,
    Vertex(VertexKey),
}

/// Closed-world SCC decomposition of `G_T = (V_T, E_T)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeSccGraph {
    vertex_to_scc: HashMap<VertexKey, SccId>,
    scc_cyclic: Vec<bool>,
    scc_leaf: Vec<bool>,
}

/// Computes the closed-world strong-reference SCC decomposition for `layouts`.
pub fn compute_type_sccs(layouts: &BTreeMap<String, MirTypeLayout>) -> TypeSccGraph {
    // Phase 1: deterministically enumerate V_T = {v_top} U V_class U V_list.
    let mut keys: Vec<VertexKey> = Vec::with_capacity(layouts.len() + 1);
    let mut key_to_id: HashMap<VertexKey, usize> = HashMap::new();
    let mut list_elem_tys: HashMap<String, TyKind> = HashMap::new();

    keys.push(VertexKey::Universal);
    key_to_id.insert(VertexKey::Universal, 0);

    for (name, layout) in layouts {
        let key = if layout.is_enum() {
            VertexKey::Enum(name.clone())
        } else {
            VertexKey::Class(name.clone())
        };
        let id = keys.len();
        keys.push(key.clone());
        key_to_id.insert(key, id);
    }

    for layout in layouts.values() {
        for field in &layout.fields {
            match &field.storage {
                MirFieldStorageKind::WeakPtr
                | MirFieldStorageKind::ScalarI64
                | MirFieldStorageKind::ScalarF64
                | MirFieldStorageKind::ScalarBool
                | MirFieldStorageKind::ScalarNullable
                | MirFieldStorageKind::DynamicAny
                | MirFieldStorageKind::InlineStruct { .. } => {}
                MirFieldStorageKind::ArcPtr { .. } => {
                    collect_list_vertices(&field.ty, layouts, &mut list_elem_tys);
                }
                MirFieldStorageKind::EnumPayload { payload_tys } => {
                    for pty in payload_tys {
                        collect_list_vertices(pty, layouts, &mut list_elem_tys);
                    }
                }
            }
        }
    }

    // Sort discovered list keys for deterministic vertex ordering.
    let mut sorted_list_keys: Vec<String> = list_elem_tys.keys().cloned().collect();
    sorted_list_keys.sort();
    for canon in &sorted_list_keys {
        let key = VertexKey::List(canon.clone());
        if !key_to_id.contains_key(&key) {
            let id = keys.len();
            keys.push(key.clone());
            key_to_id.insert(key, id);
        }
    }

    // Phase 2: build deduplicated directed strong edges E_T.
    let n = keys.len();
    let mut adj_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];

    // Universal container fan-out: (v_top, v_top) and (v_top, u) for all u in V_T.
    for u in 0..n {
        adj_sets[0].insert(u);
    }

    for (name, layout) in layouts {
        let key = if layout.is_enum() {
            VertexKey::Enum(name.clone())
        } else {
            VertexKey::Class(name.clone())
        };
        let u = key_to_id[&key];
        if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 {
            adj_sets[u].insert(0);
        }
        // ADR 0014 §1.3 & ADR 0015 §5.1: one-way `(v_Base, v_Sub)` subtype edge so any
        // strong slot of static type `Base` conservatively reaches runtime instances of `Sub`,
        // while keeping pure-scalar subclasses acyclic when siblings are cyclic.
        if let Some(ref base_name) = layout.super_class {
            match layouts.get(base_name) {
                Some(base_layout)
                    if !base_layout.is_structure
                        && (base_layout.flags & META_HAS_DYNAMIC_TAGS) == 0 =>
                {
                    let v_base = key_to_id[&VertexKey::Class(base_name.clone())];
                    adj_sets[v_base].insert(u);
                }
                Some(_) => {
                    // Base has dynamic tags or malformed struct base: fail closed to v_top.
                    if let Some(&v_base) = key_to_id.get(&VertexKey::Class(base_name.clone())) {
                        adj_sets[v_base].insert(u);
                    }
                    adj_sets[u].insert(0);
                }
                None => {
                    // Missing ancestor in closed-world layouts: fail closed to v_top.
                    adj_sets[u].insert(0);
                }
            }
        }
        let mut active_structs = HashSet::new();
        active_structs.insert(name.clone());
        collect_layout_edges(
            u,
            layout,
            layouts,
            &key_to_id,
            &mut active_structs,
            &mut adj_sets,
        );
    }

    for canon in &sorted_list_keys {
        let u = key_to_id[&VertexKey::List(canon.clone())];
        if let Some(elem_ty) = list_elem_tys.get(canon) {
            match classify_ty(elem_ty, layouts) {
                TypeTarget::Universal => {
                    adj_sets[u].insert(0);
                }
                TypeTarget::Leaf => {}
                TypeTarget::Vertex(target_key) => {
                    let target = key_to_id.get(&target_key).copied().unwrap_or(0);
                    adj_sets[u].insert(target);
                }
            }
        }
    }

    let has_self_loop: Vec<bool> = (0..n).map(|u| adj_sets[u].contains(&u)).collect();
    let adj: Vec<Vec<usize>> = adj_sets
        .into_iter()
        .map(|set| set.into_iter().collect())
        .collect();

    // Phase 3: iterative Tarjan SCC (emits components in reverse topological order).
    let raw_sccs = iterative_tarjan(n, &adj);
    let mut vertex_raw_scc = vec![0usize; n];
    for (cid, comp) in raw_sccs.iter().enumerate() {
        for &u in comp {
            vertex_raw_scc[u] = cid;
        }
    }

    let mut raw_cyclic = vec![false; raw_sccs.len()];
    let mut raw_leaf = vec![false; raw_sccs.len()];
    for (cid, comp) in raw_sccs.iter().enumerate() {
        let cyclic = comp.len() >= 2 || (comp.len() == 1 && has_self_loop[comp[0]]);
        raw_cyclic[cid] = cyclic;
        raw_leaf[cid] = !cyclic
            && comp.iter().all(|&u| {
                u != 0
                    && adj[u]
                        .iter()
                        .all(|&w| vertex_raw_scc[w] != cid && raw_leaf[vertex_raw_scc[w]])
            });
    }

    // Phase 4: assign canonical SccIds (SCC_ID_UNIVERSAL = 0, others sorted by min key).
    let mut ordered_cids: Vec<usize> = (0..raw_sccs.len()).collect();
    ordered_cids.sort_by(|&a, &b| {
        let min_a = raw_sccs[a].iter().map(|&u| &keys[u]).min();
        let min_b = raw_sccs[b].iter().map(|&u| &keys[u]).min();
        min_a.cmp(&min_b)
    });

    let mut vertex_to_scc = HashMap::with_capacity(n);
    let mut scc_cyclic = Vec::with_capacity(ordered_cids.len());
    let mut scc_leaf = Vec::with_capacity(ordered_cids.len());

    for (new_idx, cid) in ordered_cids.into_iter().enumerate() {
        let scc_id = new_idx as SccId;
        scc_cyclic.push(raw_cyclic[cid]);
        scc_leaf.push(raw_leaf[cid]);
        for &u in &raw_sccs[cid] {
            vertex_to_scc.insert(keys[u].clone(), scc_id);
        }
    }

    debug_assert_eq!(
        vertex_to_scc.get(&VertexKey::Universal).copied(),
        Some(SCC_ID_UNIVERSAL)
    );
    debug_assert!(scc_cyclic[SCC_ID_UNIVERSAL as usize]);

    TypeSccGraph {
        vertex_to_scc,
        scc_cyclic,
        scc_leaf,
    }
}

/// Sharpens `META_MAY_CYCLE` on every layout in `layouts` so the bit is set iff
/// the type's vertex belongs to a non-trivial (cycle-capable) SCC of `G_T`.
pub fn sharpen_meta_may_cycle(layouts: &mut BTreeMap<String, MirTypeLayout>) -> TypeSccGraph {
    let graph = compute_type_sccs(layouts);
    for (name, layout) in layouts.iter_mut() {
        let (_, is_cyclic) = if layout.is_enum() {
            graph.scc_of_enum(name)
        } else {
            graph.scc_of_class(name)
        };
        if is_cyclic {
            layout.flags |= META_MAY_CYCLE;
        } else {
            layout.flags &= !META_MAY_CYCLE;
        }
    }
    graph
}

impl TypeSccGraph {
    /// Returns the number of SCCs in `G_T` (including `SCC_ID_UNIVERSAL = 0`).
    pub fn scc_count(&self) -> usize {
        self.scc_cyclic.len()
    }

    /// Returns whether `id` denotes a non-trivial (cycle-capable) SCC.
    pub fn is_scc_cyclic(&self, id: SccId) -> bool {
        self.scc_cyclic.get(id as usize).copied().unwrap_or(false)
    }

    /// Returns `(scc_id, is_cyclic)` for a nominal class or struct name.
    /// Classes absent from the closed-world `type_layouts` map return
    /// `(SCC_ID_UNIVERSAL, true)`.
    pub fn scc_of_class(&self, name: &str) -> (SccId, bool) {
        match self.vertex_to_scc.get(&VertexKey::Class(name.to_string())) {
            Some(&id) => (id, self.is_scc_cyclic(id)),
            None => (SCC_ID_UNIVERSAL, true),
        }
    }

    /// Returns `(scc_id, is_cyclic)` for a nominal payload enum name.
    pub fn scc_of_enum(&self, name: &str) -> (SccId, bool) {
        match self.vertex_to_scc.get(&VertexKey::Enum(name.to_string())) {
            Some(&id) => (id, self.is_scc_cyclic(id)),
            None => (SCC_ID_UNIVERSAL, true),
        }
    }

    /// Returns `(scc_id, is_cyclic)` for any `TyKind`.
    ///
    /// Leaf types and local-only `list[T]` types whose element cannot reach `v_top`
    /// and do not appear in any `type_layouts` field cannot participate in cycles,
    /// so they receive deterministic trivial `SccId`s (`is_cyclic = false`) disjoint
    /// from `0..self.scc_count()`.
    pub fn scc_of_type(&self, ty: &TyKind) -> (SccId, bool) {
        match ty.non_null() {
            TyKind::Int64
            | TyKind::Float64
            | TyKind::Bool
            | TyKind::String
            | TyKind::Exception
            | TyKind::Vector
            | TyKind::Tensor
            | TyKind::None
            | TyKind::Void => (self.synthetic_trivial_scc(primitive_leaf_label(ty.non_null())), false),
            TyKind::Any
            | TyKind::Object
            | TyKind::Dict
            | TyKind::Tuple
            | TyKind::Closure
            | TyKind::Func { .. }
            | TyKind::Iterator
            | TyKind::Task
            | TyKind::PyObject => (SCC_ID_UNIVERSAL, true),
            TyKind::Class(name) => self.scc_of_class(name),
            TyKind::Enum(name) => self.scc_of_enum(name),
            TyKind::List(elem) => {
                if self.is_leaf_ty(elem) {
                    let key = format!("list[leaf:{}]", self.canonical_label(elem.non_null()));
                    return (self.synthetic_trivial_scc(&key), false);
                }
                if let Some(canon) = self.canonical_closed_elem_key(elem.non_null()) {
                    if let Some(&id) = self.vertex_to_scc.get(&VertexKey::List(canon.clone())) {
                        return (id, self.is_scc_cyclic(id));
                    }
                    let (elem_scc, _) = self.scc_of_type(elem);
                    if elem_scc == SCC_ID_UNIVERSAL {
                        return (SCC_ID_UNIVERSAL, true);
                    }
                    let key = format!("list[{canon}]");
                    return (self.synthetic_trivial_scc(&key), false);
                }
                (SCC_ID_UNIVERSAL, true)
            }
            TyKind::Nullable(_) => unreachable!("non_null() unwraps all Nullable layers"),
        }
    }

    /// Returns `true` iff `ty` belongs to a non-trivial (cycle-capable) SCC.
    pub fn is_type_cyclic(&self, ty: &TyKind) -> bool {
        self.scc_of_type(ty).1
    }

    /// Returns `true` iff `ty` is an acyclic leaf type (ADR 0014 §1.3).
    pub fn is_leaf_ty(&self, ty: &TyKind) -> bool {
        match ty.non_null() {
            TyKind::Int64
            | TyKind::Float64
            | TyKind::Bool
            | TyKind::String
            | TyKind::Exception
            | TyKind::Vector
            | TyKind::Tensor
            | TyKind::None
            | TyKind::Void => true,
            TyKind::Any
            | TyKind::Object
            | TyKind::Dict
            | TyKind::Tuple
            | TyKind::Closure
            | TyKind::Func { .. }
            | TyKind::Iterator
            | TyKind::Task
            | TyKind::PyObject => false,
            TyKind::Class(name) => self
                .vertex_to_scc
                .get(&VertexKey::Class(name.clone()))
                .and_then(|&id| self.scc_leaf.get(id as usize).copied())
                .unwrap_or(false),
            TyKind::Enum(name) => self
                .vertex_to_scc
                .get(&VertexKey::Enum(name.clone()))
                .and_then(|&id| self.scc_leaf.get(id as usize).copied())
                .unwrap_or(false),
            TyKind::List(elem) => self.is_leaf_ty(elem),
            TyKind::Nullable(_) => unreachable!("non_null() unwraps all Nullable layers"),
        }
    }

    /// Returns `true` iff `ty` lies in `SCC_ID_UNIVERSAL` (open/dynamic or reaches `v_top`).
    pub fn is_open_scc_ty(&self, ty: &TyKind) -> bool {
        self.scc_of_type(ty).0 == SCC_ID_UNIVERSAL
    }

    /// Maps `ty` into the reachability lattice `R_bot`.
    pub fn ty_reachability(&self, ty: &TyKind) -> ReachabilityState {
        if self.is_leaf_ty(ty) {
            return ReachabilityState::Leaf;
        }
        let (id, is_cyclic) = self.scc_of_type(ty);
        if is_cyclic {
            ReachabilityState::MayCycle(id)
        } else {
            ReachabilityState::DiffScc(id)
        }
    }

    fn canonical_closed_elem_key(&self, ty: &TyKind) -> Option<String> {
        match ty.non_null() {
            TyKind::Class(name) => {
                if self.vertex_to_scc.contains_key(&VertexKey::Class(name.clone())) {
                    Some(format!("class:{name}"))
                } else {
                    None
                }
            }
            TyKind::Enum(name) => {
                if self.vertex_to_scc.contains_key(&VertexKey::Enum(name.clone())) {
                    Some(format!("enum:{name}"))
                } else {
                    None
                }
            }
            TyKind::List(inner) => {
                if self.is_leaf_ty(inner) {
                    None
                } else {
                    self.canonical_closed_elem_key(inner.non_null())
                        .map(|k| format!("list[{k}]"))
                }
            }
            _ => None,
        }
    }

    fn canonical_label(&self, ty: &TyKind) -> String {
        match ty.non_null() {
            TyKind::Class(name) => format!("class:{name}"),
            TyKind::Enum(name) => format!("enum:{name}"),
            TyKind::List(inner) => format!("list[{}]", self.canonical_label(inner.non_null())),
            other => primitive_leaf_label(other).to_string(),
        }
    }

    fn synthetic_trivial_scc(&self, label: &str) -> SccId {
        let base = (self.scc_cyclic.len() as u32).max(1);
        if base == u32::MAX {
            return u32::MAX;
        }
        let mut hash: u32 = 0x811c_9dc5;
        for byte in label.as_bytes() {
            hash ^= u32::from(*byte);
            hash = hash.wrapping_mul(0x0100_0193);
        }
        let span = u32::MAX - base + 1;
        base + (hash % span)
    }
}

fn primitive_leaf_label(ty: &TyKind) -> &'static str {
    match ty {
        TyKind::Int64 => "int",
        TyKind::Float64 => "float",
        TyKind::Bool => "bool",
        TyKind::String => "str",
        TyKind::Exception => "exc",
        TyKind::Vector => "vec",
        TyKind::Tensor => "tensor",
        TyKind::None => "none",
        TyKind::Void => "void",
        _ => "other",
    }
}

fn canonical_elem_key_with_layouts(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> TypeTarget {
    match ty.non_null() {
        TyKind::Int64
        | TyKind::Float64
        | TyKind::Bool
        | TyKind::String
        | TyKind::Exception
        | TyKind::Vector
        | TyKind::Tensor
        | TyKind::None
        | TyKind::Void => TypeTarget::Leaf,
        TyKind::Any
        | TyKind::Object
        | TyKind::Dict
        | TyKind::Tuple
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task
        | TyKind::PyObject => TypeTarget::Universal,
        TyKind::Class(name) => match layouts.get(name) {
            Some(layout) if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 => TypeTarget::Universal,
            Some(_) => TypeTarget::Vertex(VertexKey::Class(name.clone())),
            None => TypeTarget::Universal,
        },
        TyKind::Enum(name) => match layouts.get(name) {
            Some(layout) if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 => TypeTarget::Universal,
            Some(layout) if layout.is_enum() => TypeTarget::Vertex(VertexKey::Enum(name.clone())),
            Some(_) => TypeTarget::Vertex(VertexKey::Class(name.clone())),
            None => TypeTarget::Universal,
        },
        TyKind::List(inner) => match canonical_elem_key_with_layouts(inner, layouts) {
            TypeTarget::Leaf => TypeTarget::Leaf,
            TypeTarget::Universal => TypeTarget::Universal,
            TypeTarget::Vertex(VertexKey::Class(name)) => {
                TypeTarget::Vertex(VertexKey::List(format!("class:{name}")))
            }
            TypeTarget::Vertex(VertexKey::Enum(name)) => {
                TypeTarget::Vertex(VertexKey::List(format!("enum:{name}")))
            }
            TypeTarget::Vertex(VertexKey::List(inner_key)) => {
                TypeTarget::Vertex(VertexKey::List(format!("list[{inner_key}]")))
            }
            TypeTarget::Vertex(VertexKey::Universal) => TypeTarget::Universal,
        },
        TyKind::Nullable(_) => unreachable!("non_null() unwraps all Nullable layers"),
    }
}

fn classify_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> TypeTarget {
    canonical_elem_key_with_layouts(ty, layouts)
}

fn collect_list_vertices(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
    out: &mut HashMap<String, TyKind>,
) {
    if let TyKind::List(elem) = ty.non_null() {
        if let TypeTarget::Vertex(VertexKey::List(canon)) = classify_ty(ty, layouts) {
            out.entry(canon).or_insert_with(|| elem.non_null().clone());
        }
        collect_list_vertices(elem, layouts, out);
    }
}

fn collect_layout_edges(
    owner: usize,
    layout: &MirTypeLayout,
    layouts: &BTreeMap<String, MirTypeLayout>,
    key_to_id: &HashMap<VertexKey, usize>,
    active_structs: &mut HashSet<String>,
    adj_sets: &mut [BTreeSet<usize>],
) {
    for field in &layout.fields {
        match &field.storage {
            MirFieldStorageKind::WeakPtr
            | MirFieldStorageKind::ScalarI64
            | MirFieldStorageKind::ScalarF64
            | MirFieldStorageKind::ScalarBool
            | MirFieldStorageKind::ScalarNullable => {}
            MirFieldStorageKind::DynamicAny => {
                adj_sets[owner].insert(0);
            }
            MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                let Some(sub) = layouts.get(struct_name) else {
                    adj_sets[owner].insert(0);
                    continue;
                };
                if (sub.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                    adj_sets[owner].insert(0);
                }
                if active_structs.insert(struct_name.clone()) {
                    collect_layout_edges(owner, sub, layouts, key_to_id, active_structs, adj_sets);
                    active_structs.remove(struct_name);
                } else {
                    // Malformed recursive inline struct; fail closed to universal SCC.
                    adj_sets[owner].insert(0);
                }
            }
            MirFieldStorageKind::ArcPtr { tag } => {
                let inner = field.ty.non_null();
                if matches!(
                    inner,
                    TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::None | TyKind::Void
                ) {
                    if crate::runtime::is_cycle_capable_elem_tag(*tag) {
                        adj_sets[owner].insert(0);
                    }
                    continue;
                }
                match classify_ty(inner, layouts) {
                    TypeTarget::Leaf => {}
                    TypeTarget::Universal => {
                        adj_sets[owner].insert(0);
                    }
                    TypeTarget::Vertex(target_key) => {
                        let target = key_to_id.get(&target_key).copied().unwrap_or(0);
                        adj_sets[owner].insert(target);
                    }
                }
            }
            MirFieldStorageKind::EnumPayload { payload_tys } => {
                for pty in payload_tys {
                    match classify_ty(pty.non_null(), layouts) {
                        TypeTarget::Leaf => {}
                        TypeTarget::Universal => {
                            adj_sets[owner].insert(0);
                        }
                        TypeTarget::Vertex(target_key) => {
                            let target = key_to_id.get(&target_key).copied().unwrap_or(0);
                            adj_sets[owner].insert(target);
                        }
                    }
                }
            }
        }
    }
}

fn iterative_tarjan(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    struct Frame {
        node: usize,
        next_edge: usize,
    }

    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::with_capacity(n);
    let mut call_stack: Vec<Frame> = Vec::with_capacity(n);
    let mut next_index = 0usize;
    let mut sccs = Vec::new();

    for start in 0..n {
        if index[start] != UNVISITED {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push(Frame {
            node: start,
            next_edge: 0,
        });

        while let Some(top) = call_stack.last_mut() {
            let v = top.node;
            if top.next_edge < adj[v].len() {
                let w = adj[v][top.next_edge];
                top.next_edge += 1;
                if index[w] == UNVISITED {
                    index[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push(Frame {
                        node: w,
                        next_edge: 0,
                    });
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(index[w]);
                }
            } else {
                call_stack.pop();
                if let Some(parent) = call_stack.last() {
                    lowlink[parent.node] = lowlink[parent.node].min(lowlink[v]);
                }
                if lowlink[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }

    sccs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::MirFieldLayout;
    use crate::runtime::{META_IS_STRUCTURE, META_NO_ARC_SLOTS, TAG_INT, TAG_LIST, TAG_OBJECT};

    fn make_field(idx: usize, name: &str, ty: TyKind, storage: MirFieldStorageKind) -> MirFieldLayout {
        MirFieldLayout {
            name: name.to_string(),
            ty,
            field_idx: idx,
            slot_offset: idx,
            num_slots: 1,
            byte_offset: (24 + idx * 8) as i64,
            storage,
        }
    }

    fn make_class(name: &str, id: i64, flags: i64, fields: Vec<MirFieldLayout>) -> MirTypeLayout {
        let num_slots = fields.len();
        let header_bytes = if (flags & META_IS_STRUCTURE) != 0 { 0 } else { 24 };
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: name.to_string(),
            type_id: id,
            is_structure: (flags & META_IS_STRUCTURE) != 0,
            header_bytes,
            num_slots,
            byte_size: header_bytes + num_slots * 8,
            flags,
            slot_tags: vec![TAG_INT; num_slots],
            fields,
        }
    }

    #[test]
    fn weak_edges_do_not_create_cycles() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Parent".to_string(),
            make_class(
                "Parent",
                1,
                0,
                vec![make_field(
                    0,
                    "child",
                    TyKind::nullable(TyKind::Class("Child".to_string())),
                    MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                )],
            ),
        );
        layouts.insert(
            "Child".to_string(),
            make_class(
                "Child",
                2,
                0,
                vec![make_field(
                    0,
                    "parent",
                    TyKind::nullable(TyKind::Class("Parent".to_string())),
                    MirFieldStorageKind::WeakPtr,
                )],
            ),
        );

        let graph = sharpen_meta_may_cycle(&mut layouts);
        assert!(!graph.scc_of_class("Parent").1);
        assert!(!graph.scc_of_class("Child").1);
        assert!(graph.is_leaf_ty(&TyKind::Class("Parent".to_string())));
        assert!(graph.is_leaf_ty(&TyKind::Class("Child".to_string())));
        assert_eq!(layouts["Parent"].flags & META_MAY_CYCLE, 0);
        assert_eq!(layouts["Child"].flags & META_MAY_CYCLE, 0);
    }

    #[test]
    fn towers_graph_keeps_closed_scc_disjoint_from_universal_and_wrapper() {
        let mut layouts = BTreeMap::new();
        let disk_ty = TyKind::Class("TowersDisk".to_string());
        let piles_ty = TyKind::list_of(TyKind::nullable(disk_ty.clone()));
        layouts.insert(
            "TowersDisk".to_string(),
            make_class(
                "TowersDisk",
                1,
                META_MAY_CYCLE,
                vec![
                    make_field(0, "size", TyKind::Int64, MirFieldStorageKind::ScalarI64),
                    make_field(
                        1,
                        "next",
                        TyKind::nullable(disk_ty.clone()),
                        MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    ),
                ],
            ),
        );
        layouts.insert(
            "Towers".to_string(),
            make_class(
                "Towers",
                2,
                META_MAY_CYCLE,
                vec![make_field(
                    0,
                    "piles",
                    piles_ty.clone(),
                    MirFieldStorageKind::ArcPtr { tag: TAG_LIST },
                )],
            ),
        );
        layouts.insert(
            "Box".to_string(),
            make_class(
                "Box",
                3,
                0,
                vec![make_field(0, "x", TyKind::Any, MirFieldStorageKind::DynamicAny)],
            ),
        );

        let graph = sharpen_meta_may_cycle(&mut layouts);
        let (disk_scc, disk_cyc) = graph.scc_of_class("TowersDisk");
        let (towers_scc, towers_cyc) = graph.scc_of_class("Towers");
        let (piles_scc, piles_cyc) = graph.scc_of_type(&piles_ty);
        let (box_scc, box_cyc) = graph.scc_of_class("Box");

        assert!(disk_cyc);
        assert_ne!(disk_scc, SCC_ID_UNIVERSAL);
        assert!(!towers_cyc);
        assert_ne!(towers_scc, disk_scc);
        assert!(!piles_cyc);
        assert_ne!(piles_scc, disk_scc);
        // Unwrapping Nullable in List(T) shares the same vertex key.
        assert_eq!(
            graph.scc_of_type(&TyKind::list_of(disk_ty.clone())),
            (piles_scc, false)
        );
        assert_eq!((box_scc, box_cyc), (SCC_ID_UNIVERSAL, true));
        // Local-only list[Box] reaches v_top via Box -> joins universal SCC.
        assert_eq!(
            graph.scc_of_type(&TyKind::list_of(TyKind::Class("Box".to_string()))),
            (SCC_ID_UNIVERSAL, true)
        );
        // META_MAY_CYCLE sharpened: TowersDisk and Box set, Towers cleared.
        assert_ne!(layouts["TowersDisk"].flags & META_MAY_CYCLE, 0);
        assert_ne!(layouts["Box"].flags & META_MAY_CYCLE, 0);
        assert_eq!(layouts["Towers"].flags & META_MAY_CYCLE, 0);
        assert!(!graph.is_leaf_ty(&TyKind::Class("Towers".to_string())));
        assert_eq!(
            graph.ty_reachability(&TyKind::Class("Towers".to_string())),
            ReachabilityState::DiffScc(towers_scc)
        );
    }

    #[test]
    fn inline_struct_flattening_and_opaque_classes_and_dynamic_tags() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Link".to_string(),
            make_class(
                "Link",
                1,
                META_IS_STRUCTURE,
                vec![make_field(
                    0,
                    "target",
                    TyKind::nullable(TyKind::Class("Node".to_string())),
                    MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                )],
            ),
        );
        layouts.insert(
            "Node".to_string(),
            make_class(
                "Node",
                2,
                0,
                vec![make_field(
                    0,
                    "link",
                    TyKind::Class("Link".to_string()),
                    MirFieldStorageKind::InlineStruct {
                        struct_name: "Link".to_string(),
                        byte_size: 8,
                        num_slots: 1,
                    },
                )],
            ),
        );
        layouts.insert(
            "DynClass".to_string(),
            make_class("DynClass", 3, META_HAS_DYNAMIC_TAGS, vec![]),
        );
        layouts.insert(
            "Point".to_string(),
            make_class(
                "Point",
                4,
                META_IS_STRUCTURE | META_NO_ARC_SLOTS,
                vec![make_field(0, "x", TyKind::Int64, MirFieldStorageKind::ScalarI64)],
            ),
        );

        let graph = sharpen_meta_may_cycle(&mut layouts);
        assert!(graph.scc_of_class("Node").1);
        assert!(!graph.scc_of_class("Link").1);
        assert_eq!(graph.scc_of_class("DynClass"), (SCC_ID_UNIVERSAL, true));
        assert_eq!(graph.scc_of_class("MissingOpaque"), (SCC_ID_UNIVERSAL, true));
        assert!(graph.is_leaf_ty(&TyKind::Class("Point".to_string())));
        assert!(graph.is_leaf_ty(&TyKind::list_of(TyKind::Class("Point".to_string()))));
        assert_eq!(
            graph.scc_of_type(&TyKind::untyped_list()),
            (SCC_ID_UNIVERSAL, true)
        );
    }

    #[test]
    fn canonical_scc_ids_and_reachability_join_laws() {
        let mut a = BTreeMap::new();
        let mut b = BTreeMap::new();
        let c1 = make_class(
            "Alpha",
            1,
            0,
            vec![make_field(
                0,
                "next",
                TyKind::nullable(TyKind::Class("Alpha".to_string())),
                MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
            )],
        );
        let c2 = make_class(
            "Beta",
            2,
            0,
            vec![make_field(
                0,
                "next",
                TyKind::nullable(TyKind::Class("Beta".to_string())),
                MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
            )],
        );
        a.insert("Alpha".to_string(), c1.clone());
        a.insert("Beta".to_string(), c2.clone());
        b.insert("Beta".to_string(), c2);
        b.insert("Alpha".to_string(), c1);

        let ga = compute_type_sccs(&a);
        let gb = compute_type_sccs(&b);
        assert_eq!(ga.scc_of_class("Alpha"), gb.scc_of_class("Alpha"));
        assert_eq!(ga.scc_of_class("Beta"), gb.scc_of_class("Beta"));
        assert_eq!(ga.scc_of_class("Alpha").0, 1);
        assert_eq!(ga.scc_of_class("Beta").0, 2);

        let states = [
            ReachabilityState::Bottom,
            ReachabilityState::Leaf,
            ReachabilityState::DiffScc(3),
            ReachabilityState::MayCycle(1),
            ReachabilityState::MayCycle(2),
            ReachabilityState::MayCycle(SCC_ID_UNIVERSAL),
        ];
        for &x in &states {
            assert_eq!(x.join(x), x);
            assert_eq!(ReachabilityState::Bottom.join(x), x);
            for &y in &states {
                assert_eq!(x.join(y), y.join(x));
                for &z in &states {
                    assert_eq!(x.join(y).join(z), x.join(y.join(z)));
                }
            }
        }
        assert_eq!(
            ReachabilityState::MayCycle(1).join(ReachabilityState::MayCycle(2)),
            ReachabilityState::MayCycle(SCC_ID_UNIVERSAL)
        );
    }

    #[test]
    fn milestone_4a_enum_type_scc_closed_and_leaf() {
        let mut layouts = BTreeMap::new();
        // Closed recursive `JsonValue` <-> `JsonObject` <-> `list[JsonValue]`
        let json_obj = make_class(
            "JsonObject",
            1,
            0,
            vec![
                make_field(
                    0,
                    "names",
                    TyKind::list_of(TyKind::String),
                    MirFieldStorageKind::ArcPtr { tag: TAG_LIST },
                ),
                make_field(
                    1,
                    "values",
                    TyKind::list_of(TyKind::Enum("JsonValue".into())),
                    MirFieldStorageKind::ArcPtr { tag: TAG_LIST },
                ),
            ],
        );
        let json_val = MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "JsonValue".into(),
            type_id: 2,
            is_structure: false,
            header_bytes: 24,
            num_slots: 3,
            byte_size: 48,
            flags: 0,
            slot_tags: vec![
                crate::runtime::TAG_INT,
                crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                crate::runtime::SLOT_TAG_DYNAMIC_TAG,
            ],
            fields: vec![
                make_field(0, "__disc", TyKind::Int64, MirFieldStorageKind::ScalarI64),
                MirFieldLayout {
                    name: "__payload_0".into(),
                    ty: TyKind::Any,
                    field_idx: 1,
                    slot_offset: 1,
                    num_slots: 2,
                    byte_offset: 32,
                    storage: MirFieldStorageKind::EnumPayload {
                        payload_tys: vec![
                            TyKind::Bool,
                            TyKind::String,
                            TyKind::list_of(TyKind::Enum("JsonValue".into())),
                            TyKind::Class("JsonObject".into()),
                        ],
                    },
                },
            ],
        };
        // Non-recursive acyclic leaf `RbKey` with scalar + value-struct `Vector2D`
        let vec2 = MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Vector2D".into(),
            type_id: 3,
            is_structure: true,
            header_bytes: 24,
            num_slots: 2,
            byte_size: 40,
            flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
            slot_tags: vec![crate::runtime::TAG_FLOAT, crate::runtime::TAG_FLOAT],
            fields: vec![
                make_field(0, "x", TyKind::Float64, MirFieldStorageKind::ScalarF64),
                make_field(1, "y", TyKind::Float64, MirFieldStorageKind::ScalarF64),
            ],
        };
        let rb_key = MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "RbKey".into(),
            type_id: 4,
            is_structure: false,
            header_bytes: 24,
            num_slots: 3,
            byte_size: 48,
            flags: 0,
            slot_tags: vec![
                crate::runtime::TAG_INT,
                crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                crate::runtime::SLOT_TAG_DYNAMIC_TAG,
            ],
            fields: vec![
                make_field(0, "__disc", TyKind::Int64, MirFieldStorageKind::ScalarI64),
                MirFieldLayout {
                    name: "__payload_0".into(),
                    ty: TyKind::Any,
                    field_idx: 1,
                    slot_offset: 1,
                    num_slots: 2,
                    byte_offset: 32,
                    storage: MirFieldStorageKind::EnumPayload {
                        payload_tys: vec![TyKind::Int64, TyKind::Class("Vector2D".into())],
                    },
                },
            ],
        };
        // Open enum with `Any` payload must enter `SCC_ID_UNIVERSAL`.
        let dyn_enum = MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "DynBox".into(),
            type_id: 5,
            is_structure: false,
            header_bytes: 24,
            num_slots: 3,
            byte_size: 48,
            flags: 0,
            slot_tags: vec![
                crate::runtime::TAG_INT,
                crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                crate::runtime::SLOT_TAG_DYNAMIC_TAG,
            ],
            fields: vec![
                make_field(0, "__disc", TyKind::Int64, MirFieldStorageKind::ScalarI64),
                MirFieldLayout {
                    name: "__payload_0".into(),
                    ty: TyKind::Any,
                    field_idx: 1,
                    slot_offset: 1,
                    num_slots: 2,
                    byte_offset: 32,
                    storage: MirFieldStorageKind::EnumPayload {
                        payload_tys: vec![TyKind::Any],
                    },
                },
            ],
        };
        layouts.insert("JsonObject".into(), json_obj);
        layouts.insert("JsonValue".into(), json_val);
        layouts.insert("Vector2D".into(), vec2);
        layouts.insert("RbKey".into(), rb_key);
        layouts.insert("DynBox".into(), dyn_enum);

        let graph = sharpen_meta_may_cycle(&mut layouts);

        let (jv_scc, jv_cyc) = graph.scc_of_enum("JsonValue");
        let (jo_scc, jo_cyc) = graph.scc_of_class("JsonObject");
        assert!(jv_cyc && jo_cyc, "JsonValue and JsonObject must form a cyclic SCC");
        assert_eq!(jv_scc, jo_scc, "JsonValue and JsonObject must share the same closed SCC");
        assert_ne!(jv_scc, SCC_ID_UNIVERSAL, "closed recursive JsonValue must NOT collapse into SCC_ID_UNIVERSAL");
        assert_ne!(layouts["JsonValue"].flags & META_MAY_CYCLE, 0);
        assert_ne!(layouts["JsonObject"].flags & META_MAY_CYCLE, 0);

        let (rk_scc, rk_cyc) = graph.scc_of_enum("RbKey");
        assert!(!rk_cyc, "RbKey(int | Vector2D) must be acyclic");
        assert_ne!(rk_scc, SCC_ID_UNIVERSAL);
        assert_eq!(layouts["RbKey"].flags & META_MAY_CYCLE, 0);
        assert!(graph.is_leaf_ty(&TyKind::Enum("RbKey".into())));

        assert_eq!(graph.scc_of_enum("DynBox"), (SCC_ID_UNIVERSAL, true));
        assert_ne!(layouts["DynBox"].flags & META_MAY_CYCLE, 0);
    }

    #[test]
    fn typed_func_field_places_owner_and_wrapper_in_universal_scc() {
        let mut layouts = BTreeMap::new();
        let packet_ty = TyKind::Class("Packet".to_string());
        let tcb_ty = TyKind::Class("TaskControlBlock".to_string());
        let fn_ty = TyKind::Func {
            params: vec![TyKind::nullable(packet_ty.clone())],
            ret: Box::new(TyKind::nullable(tcb_ty.clone())),
        };
        layouts.insert(
            "Packet".to_string(),
            make_class(
                "Packet",
                1,
                0,
                vec![make_field(
                    0,
                    "link",
                    TyKind::nullable(packet_ty.clone()),
                    MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                )],
            ),
        );
        layouts.insert(
            "TaskControlBlock".to_string(),
            make_class(
                "TaskControlBlock",
                2,
                0,
                vec![make_field(
                    0,
                    "function",
                    fn_ty.clone(),
                    MirFieldStorageKind::ArcPtr {
                        tag: crate::runtime::TAG_CLOSURE,
                    },
                )],
            ),
        );
        layouts.insert(
            "Scheduler".to_string(),
            make_class(
                "Scheduler",
                3,
                0,
                vec![make_field(
                    0,
                    "task_list",
                    TyKind::nullable(tcb_ty.clone()),
                    MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                )],
            ),
        );

        let graph = sharpen_meta_may_cycle(&mut layouts);
        assert_eq!(graph.scc_of_type(&fn_ty), (SCC_ID_UNIVERSAL, true));
        assert!(!graph.is_leaf_ty(&fn_ty));
        assert_eq!(graph.scc_of_class("TaskControlBlock"), (SCC_ID_UNIVERSAL, true));
        assert_eq!(graph.scc_of_class("Scheduler"), (SCC_ID_UNIVERSAL, true));
        assert_ne!(layouts["TaskControlBlock"].flags & META_MAY_CYCLE, 0);
        assert_ne!(layouts["Scheduler"].flags & META_MAY_CYCLE, 0);
        // Closed cyclic Packet must stay sharp outside SCC_ID_UNIVERSAL.
        let (pkt_scc, pkt_cyc) = graph.scc_of_class("Packet");
        assert!(pkt_cyc);
        assert_ne!(pkt_scc, SCC_ID_UNIVERSAL);
    }

    #[test]
    fn single_inheritance_delta_blue_hierarchy_and_plain_subclass_leaf_precision() {
        let mut layouts = BTreeMap::new();
        let make_sub = |name: &str,
                        id: i64,
                        sup: Option<&str>,
                        fields: Vec<MirFieldLayout>|
         -> MirTypeLayout {
            let mut l = make_class(name, id, 0, fields);
            l.super_class = sup.map(str::to_string);
            l
        };

        // AbstractConstraint (root) -> BinaryConstraint -> EqualityConstraint
        // AbstractConstraint (root) -> PlainConstraint (pure scalar subclass -> stays acyclic leaf!)
        // Variable <-> list[AbstractConstraint] / AbstractConstraint?
        // Planner (scalar-only -> acyclic leaf)
        layouts.insert(
            "AbstractConstraint".to_string(),
            make_sub("AbstractConstraint", 1, None, vec![]),
        );
        layouts.insert(
            "BinaryConstraint".to_string(),
            make_sub(
                "BinaryConstraint",
                2,
                Some("AbstractConstraint"),
                vec![
                    make_field(
                        0,
                        "v1",
                        TyKind::Class("Variable".to_string()),
                        MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    ),
                    make_field(
                        1,
                        "v2",
                        TyKind::Class("Variable".to_string()),
                        MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    ),
                ],
            ),
        );
        layouts.insert(
            "EqualityConstraint".to_string(),
            make_sub(
                "EqualityConstraint",
                3,
                Some("BinaryConstraint"),
                vec![
                    make_field(
                        0,
                        "v1",
                        TyKind::Class("Variable".to_string()),
                        MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    ),
                    make_field(
                        1,
                        "v2",
                        TyKind::Class("Variable".to_string()),
                        MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    ),
                ],
            ),
        );
        layouts.insert(
            "PlainConstraint".to_string(),
            make_sub(
                "PlainConstraint",
                4,
                Some("AbstractConstraint"),
                vec![make_field(
                    0,
                    "tag",
                    TyKind::Int64,
                    MirFieldStorageKind::ScalarI64,
                )],
            ),
        );
        layouts.insert(
            "Variable".to_string(),
            make_sub(
                "Variable",
                5,
                None,
                vec![
                    make_field(
                        0,
                        "constraints",
                        TyKind::list_of(TyKind::Class("AbstractConstraint".to_string())),
                        MirFieldStorageKind::ArcPtr { tag: TAG_LIST },
                    ),
                    make_field(
                        1,
                        "determined_by",
                        TyKind::nullable(TyKind::Class("AbstractConstraint".to_string())),
                        MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    ),
                ],
            ),
        );
        layouts.insert(
            "Planner".to_string(),
            make_sub(
                "Planner",
                6,
                None,
                vec![make_field(
                    0,
                    "current_mark",
                    TyKind::Int64,
                    MirFieldStorageKind::ScalarI64,
                )],
            ),
        );

        let graph = sharpen_meta_may_cycle(&mut layouts);
        let (abs_scc, abs_cyc) = graph.scc_of_class("AbstractConstraint");
        let (bin_scc, bin_cyc) = graph.scc_of_class("BinaryConstraint");
        let (eq_scc, eq_cyc) = graph.scc_of_class("EqualityConstraint");
        let (var_scc, var_cyc) = graph.scc_of_class("Variable");
        assert!(abs_cyc && bin_cyc && eq_cyc && var_cyc);
        assert_ne!(abs_scc, SCC_ID_UNIVERSAL);
        assert_eq!(abs_scc, bin_scc);
        assert_eq!(abs_scc, eq_scc);
        assert_eq!(abs_scc, var_scc);

        // Pure-scalar subclass `PlainConstraint` and `Planner` remain acyclic leaves!
        assert!(!graph.scc_of_class("PlainConstraint").1);
        assert_eq!(layouts["PlainConstraint"].flags & META_MAY_CYCLE, 0);
        assert!(graph.is_leaf_ty(&TyKind::Class("PlainConstraint".to_string())));
        assert!(!graph.scc_of_class("Planner").1);
        assert_eq!(layouts["Planner"].flags & META_MAY_CYCLE, 0);
        assert!(graph.is_leaf_ty(&TyKind::Class("Planner".to_string())));
    }

    #[test]
    fn single_inheritance_dynamic_any_subclass_propagates_universal_to_base() {
        let mut layouts = BTreeMap::new();
        layouts.insert("Base".to_string(), make_class("Base", 1, 0, vec![]));
        let mut dyn_sub = make_class(
            "DynSub",
            2,
            0,
            vec![make_field(
                0,
                "payload",
                TyKind::Any,
                MirFieldStorageKind::DynamicAny,
            )],
        );
        dyn_sub.super_class = Some("Base".to_string());
        layouts.insert("DynSub".to_string(), dyn_sub);

        let graph = sharpen_meta_may_cycle(&mut layouts);
        assert_eq!(graph.scc_of_class("DynSub"), (SCC_ID_UNIVERSAL, true));
        assert_eq!(graph.scc_of_class("Base"), (SCC_ID_UNIVERSAL, true));
        assert_ne!(layouts["Base"].flags & META_MAY_CYCLE, 0);
    }
}
