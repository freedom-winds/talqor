mod harness;

use harness::Benchmark;
use std::process::ExitCode;

const INITIAL_VECTOR_SIZE: usize = 10;
const UNVISITED: i32 = 2147483647;
const MAX_NON_BACK_PREDS: usize = 32 * 1024;
const NONE: usize = usize::MAX;

struct SomVector<T> {
    storage: Vec<T>,
    first_idx: usize,
    last_idx: usize,
}

impl<T: Copy + Default> SomVector<T> {
    fn new(size: usize) -> Self {
        let storage = if size > 0 {
            vec![T::default(); size]
        } else {
            Vec::new()
        };
        Self {
            storage,
            first_idx: 0,
            last_idx: 0,
        }
    }

    fn append(&mut self, elem: T) {
        if self.storage.is_empty() {
            self.storage.resize(INITIAL_VECTOR_SIZE, T::default());
        } else if self.last_idx >= self.storage.len() {
            self.storage.resize(self.storage.len() * 2, T::default());
        }
        self.storage[self.last_idx] = elem;
        self.last_idx += 1;
    }

    fn is_empty(&self) -> bool {
        self.last_idx == self.first_idx
    }

    fn size(&self) -> usize {
        self.last_idx - self.first_idx
    }

    fn remove_first(&mut self) -> T {
        if self.is_empty() {
            return T::default();
        }
        let val = self.storage[self.first_idx];
        self.first_idx += 1;
        val
    }

    fn for_each<F: FnMut(T)>(&self, mut f: F) {
        for i in self.first_idx..self.last_idx {
            f(self.storage[i]);
        }
    }

    fn has_some<F: FnMut(T) -> bool>(&self, mut pred: F) -> bool {
        for i in self.first_idx..self.last_idx {
            if pred(self.storage[i]) {
                return true;
            }
        }
        false
    }
}

struct SomIntSet {
    items: SomVector<i32>,
}

impl SomIntSet {
    fn new(size: usize) -> Self {
        Self {
            items: SomVector::new(size),
        }
    }

    fn size(&self) -> usize {
        self.items.size()
    }

    fn contains(&self, val: i32) -> bool {
        self.items.has_some(|it| it == val)
    }

    fn add(&mut self, val: i32) {
        if !self.contains(val) {
            self.items.append(val);
        }
    }
}

struct SomIdentitySet {
    items: SomVector<usize>,
}

impl SomIdentitySet {
    fn new(size: usize) -> Self {
        Self {
            items: SomVector::new(size),
        }
    }

    fn contains(&self, obj: usize) -> bool {
        self.items.has_some(|it| it == obj)
    }

    fn add(&mut self, obj: usize) {
        if !self.contains(obj) {
            self.items.append(obj);
        }
    }
}

struct DictEntry {
    hash: i32,
    key: usize,
    value: i32,
    next: usize,
}

struct SomIdentityDict {
    buckets: Vec<usize>,
    pool: Vec<DictEntry>,
    size: usize,
}

impl SomIdentityDict {
    fn new(capacity: usize) -> Self {
        Self {
            buckets: vec![NONE; capacity],
            pool: Vec::new(),
            size: 0,
        }
    }

    fn compute_hash(key_hash: i32) -> i32 {
        let h = key_hash as u32;
        (h ^ (h >> 16)) as i32
    }

    fn bucket_idx(&self, hash: i32) -> usize {
        ((self.buckets.len() as i32 - 1) & hash) as usize
    }

    fn new_entry(&mut self, key: usize, value: i32, hash: i32) -> usize {
        let idx = self.pool.len();
        self.pool.push(DictEntry {
            hash,
            key,
            value,
            next: NONE,
        });
        idx
    }

    fn resize(&mut self) {
        let old_len = self.buckets.len();
        let old_buckets = std::mem::replace(&mut self.buckets, vec![NONE; old_len * 2]);
        let new_mask = (self.buckets.len() as i32) - 1;
        for (i, &head) in old_buckets.iter().enumerate() {
            let mut current = head;
            if current == NONE {
                continue;
            }
            if self.pool[current].next == NONE {
                let h = self.pool[current].hash;
                self.buckets[(h & new_mask) as usize] = current;
            } else {
                let mut lo_head = NONE;
                let mut lo_tail = NONE;
                let mut hi_head = NONE;
                let mut hi_tail = NONE;
                while current != NONE {
                    let next = self.pool[current].next;
                    if (self.pool[current].hash & (old_len as i32)) == 0 {
                        if lo_tail == NONE {
                            lo_head = current;
                        } else {
                            self.pool[lo_tail].next = current;
                        }
                        lo_tail = current;
                    } else {
                        if hi_tail == NONE {
                            hi_head = current;
                        } else {
                            self.pool[hi_tail].next = current;
                        }
                        hi_tail = current;
                    }
                    current = next;
                }
                if lo_tail != NONE {
                    self.pool[lo_tail].next = NONE;
                    self.buckets[i] = lo_head;
                }
                if hi_tail != NONE {
                    self.pool[hi_tail].next = NONE;
                    self.buckets[i + old_len] = hi_head;
                }
            }
        }
    }

    fn at(&self, key: usize, key_hash: i32) -> i32 {
        let hash = Self::compute_hash(key_hash);
        let mut e = self.buckets[self.bucket_idx(hash)];
        while e != NONE {
            let entry = &self.pool[e];
            if entry.hash == hash && entry.key == key {
                return entry.value;
            }
            e = entry.next;
        }
        0
    }

    fn at_put(&mut self, key: usize, key_hash: i32, value: i32) {
        let hash = Self::compute_hash(key_hash);
        let idx = self.bucket_idx(hash);
        let mut current = self.buckets[idx];
        if current == NONE {
            self.buckets[idx] = self.new_entry(key, value, hash);
            self.size += 1;
        } else {
            loop {
                if self.pool[current].hash == hash && self.pool[current].key == key {
                    self.pool[current].value = value;
                    return;
                }
                let next = self.pool[current].next;
                if next == NONE {
                    self.size += 1;
                    let entry = self.new_entry(key, value, hash);
                    self.pool[current].next = entry;
                    break;
                }
                current = next;
            }
        }
        if self.size > self.buckets.len() {
            self.resize();
        }
    }

    fn remove_all(&mut self) {
        self.buckets.fill(NONE);
        self.pool.clear();
        self.size = 0;
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BasicBlockClass {
    Top,
    NonHeader,
    Reducible,
    SelfLoop,
    Irreducible,
    Dead,
}

struct BasicBlock {
    name: i32,
    in_edges: SomVector<usize>,
    out_edges: SomVector<usize>,
}

impl BasicBlock {
    fn new(name: i32) -> Self {
        Self {
            name,
            in_edges: SomVector::new(2),
            out_edges: SomVector::new(2),
        }
    }

    fn get_num_pred(&self) -> usize {
        self.in_edges.size()
    }
}

struct BasicBlockEdge {
    #[allow(dead_code)]
    from: usize,
    #[allow(dead_code)]
    to: usize,
}

struct ControlFlowGraph {
    blocks: Vec<BasicBlock>,
    edges: Vec<BasicBlockEdge>,
    start_basic_block: usize,
    basic_blocks: SomVector<usize>,
    edge_list: SomVector<usize>,
}

impl ControlFlowGraph {
    fn new() -> Self {
        Self {
            blocks: Vec::new(),
            edges: Vec::new(),
            start_basic_block: NONE,
            basic_blocks: SomVector::new(0),
            edge_list: SomVector::new(0),
        }
    }

    fn create_node(&mut self, name: i32) -> usize {
        let idx = name as usize;
        let existing = if idx < self.basic_blocks.storage.len() {
            self.basic_blocks.storage[idx]
        } else {
            NONE
        };
        let node = if existing == NONE {
            let id = self.blocks.len();
            self.blocks.push(BasicBlock::new(name));
            if self.basic_blocks.storage.is_empty() {
                self.basic_blocks
                    .storage
                    .resize((idx + 1).max(INITIAL_VECTOR_SIZE), NONE);
            } else if idx >= self.basic_blocks.storage.len() {
                let mut new_len = self.basic_blocks.storage.len();
                while new_len <= idx {
                    new_len *= 2;
                }
                self.basic_blocks.storage.resize(new_len, NONE);
            }
            self.basic_blocks.storage[idx] = id;
            if self.basic_blocks.last_idx < idx + 1 {
                self.basic_blocks.last_idx = idx + 1;
            }
            id
        } else {
            existing
        };
        if self.num_nodes() == 1 {
            self.start_basic_block = node;
        }
        node
    }

    fn add_edge(&mut self, from_name: i32, to_name: i32) {
        let from = self.create_node(from_name);
        let to = self.create_node(to_name);
        self.blocks[from].out_edges.append(to);
        self.blocks[to].in_edges.append(from);
        let edge_id = self.edges.len();
        self.edges.push(BasicBlockEdge { from, to });
        self.edge_list.append(edge_id);
    }

    fn num_nodes(&self) -> usize {
        self.basic_blocks.size()
    }
}

struct SimpleLoop {
    #[allow(dead_code)]
    is_reducible: bool,
    parent: usize,
    is_root: bool,
    nesting_level: i32,
    depth_level: i32,
    counter: i32,
    basic_blocks: SomIdentitySet,
    children: SomIdentitySet,
    #[allow(dead_code)]
    header: usize,
}

impl SimpleLoop {
    fn new(bb: usize, is_reducible: bool) -> Self {
        let mut basic_blocks = SomIdentitySet::new(INITIAL_VECTOR_SIZE);
        if bb != NONE {
            basic_blocks.add(bb);
        }
        Self {
            is_reducible,
            parent: NONE,
            is_root: false,
            nesting_level: 0,
            depth_level: 0,
            counter: 0,
            basic_blocks,
            children: SomIdentitySet::new(INITIAL_VECTOR_SIZE),
            header: bb,
        }
    }

    fn set_nesting_level(&mut self, level: i32) {
        self.nesting_level = level;
        if level == 0 {
            self.is_root = true;
        }
    }
}

struct LoopStructureGraph {
    loop_counter: i32,
    loops: Vec<SimpleLoop>,
    root: usize,
}

impl LoopStructureGraph {
    fn new() -> Self {
        let mut root_loop = SimpleLoop::new(NONE, true);
        root_loop.set_nesting_level(0);
        root_loop.counter = 0;
        Self {
            loop_counter: 1,
            loops: vec![root_loop],
            root: 0,
        }
    }

    fn create_new_loop(&mut self, bb: usize, is_reducible: bool) -> usize {
        let id = self.loops.len();
        let mut l = SimpleLoop::new(bb, is_reducible);
        l.counter = self.loop_counter;
        self.loop_counter += 1;
        self.loops.push(l);
        id
    }

    fn set_parent(&mut self, child: usize, parent: usize) {
        self.loops[child].parent = parent;
        self.loops[parent].children.add(child);
    }

    fn calculate_nesting_level_rec(&mut self, loop_id: usize, depth: i32) {
        self.loops[loop_id].depth_level = depth;
        let first = self.loops[loop_id].children.items.first_idx;
        let last = self.loops[loop_id].children.items.last_idx;
        for pos in first..last {
            let child = self.loops[loop_id].children.items.storage[pos];
            self.calculate_nesting_level_rec(child, depth + 1);
            let new_level = self.loops[loop_id]
                .nesting_level
                .max(1 + self.loops[child].nesting_level);
            self.loops[loop_id].set_nesting_level(new_level);
        }
    }

    fn calculate_nesting_level(&mut self) {
        let n = self.loops.len();
        for id in 0..n {
            if !self.loops[id].is_root && self.loops[id].parent == NONE {
                self.set_parent(id, self.root);
            }
        }
        self.calculate_nesting_level_rec(self.root, 0);
    }

    fn num_loops(&self) -> usize {
        self.loops.len()
    }
}

struct UnionFindNode {
    parent: usize,
    bb: usize,
    dfs_number: i32,
    loop_id: usize,
}

impl UnionFindNode {
    fn new() -> Self {
        Self {
            parent: NONE,
            bb: NONE,
            dfs_number: 0,
            loop_id: NONE,
        }
    }

    fn init_node(&mut self, self_id: usize, bb: usize, dfs_num: i32) {
        self.parent = self_id;
        self.bb = bb;
        self.dfs_number = dfs_num;
        self.loop_id = NONE;
    }
}

fn uf_find_set(nodes: &mut [UnionFindNode], start: usize) -> usize {
    let mut node_list = SomVector::new(0);
    let mut node = start;
    while node != nodes[node].parent {
        let p = nodes[node].parent;
        if p != nodes[p].parent {
            node_list.append(node);
        }
        node = p;
    }
    node_list.for_each(|item| {
        nodes[item].parent = node;
    });
    node
}

struct HavlakLoopFinder<'a> {
    cfg: &'a ControlFlowGraph,
    lsg: &'a mut LoopStructureGraph,
    non_back_preds: Vec<SomIntSet>,
    back_preds: Vec<SomVector<i32>>,
    number: SomIdentityDict,
    header: Vec<i32>,
    node_type: Vec<BasicBlockClass>,
    last: Vec<i32>,
    nodes: Vec<UnionFindNode>,
}

impl<'a> HavlakLoopFinder<'a> {
    fn new(cfg: &'a ControlFlowGraph, lsg: &'a mut LoopStructureGraph) -> Self {
        Self {
            cfg,
            lsg,
            non_back_preds: Vec::new(),
            back_preds: Vec::new(),
            number: SomIdentityDict::new(16),
            header: Vec::new(),
            node_type: Vec::new(),
            last: Vec::new(),
            nodes: Vec::new(),
        }
    }

    fn is_ancestor(&self, w: i32, v: i32) -> bool {
        w <= v && v <= self.last[w as usize]
    }

    fn do_dfs(&mut self, current_node: usize, current: i32) -> i32 {
        self.nodes[current as usize].init_node(current as usize, current_node, current);
        let key_hash = self.cfg.blocks[current_node].name;
        self.number.at_put(current_node, key_hash, current);
        let mut last_id = current;
        let out_edges = &self.cfg.blocks[current_node].out_edges;
        for pos in out_edges.first_idx..out_edges.last_idx {
            let target = out_edges.storage[pos];
            let target_hash = self.cfg.blocks[target].name;
            if self.number.at(target, target_hash) == UNVISITED {
                last_id = self.do_dfs(target, last_id + 1);
            }
        }
        self.last[current as usize] = last_id;
        last_id
    }

    fn init_all_nodes(&mut self) {
        let bb_vec = &self.cfg.basic_blocks;
        for pos in bb_vec.first_idx..bb_vec.last_idx {
            let bb = bb_vec.storage[pos];
            if bb != NONE {
                let h = self.cfg.blocks[bb].name;
                self.number.at_put(bb, h, UNVISITED);
            }
        }
        self.do_dfs(self.cfg.start_basic_block, 0);
    }

    fn process_edges(&mut self, node_w: usize, w: i32) {
        if self.cfg.blocks[node_w].get_num_pred() == 0 {
            return;
        }
        let in_edges = &self.cfg.blocks[node_w].in_edges;
        for pos in in_edges.first_idx..in_edges.last_idx {
            let node_v = in_edges.storage[pos];
            let v_hash = self.cfg.blocks[node_v].name;
            let v = self.number.at(node_v, v_hash);
            if v != UNVISITED {
                if self.is_ancestor(w, v) {
                    self.back_preds[w as usize].append(v);
                } else {
                    self.non_back_preds[w as usize].add(v);
                }
            }
        }
    }

    fn identify_edges(&mut self, size: usize) {
        for w in 0..size {
            self.header[w] = 0;
            self.node_type[w] = BasicBlockClass::NonHeader;
            let node_w = self.nodes[w].bb;
            if node_w == NONE {
                self.node_type[w] = BasicBlockClass::Dead;
            } else {
                self.process_edges(node_w, w as i32);
            }
        }
    }

    fn step_d(&mut self, w: usize, node_pool: &mut SomVector<usize>) {
        let bp = &self.back_preds[w];
        for pos in bp.first_idx..bp.last_idx {
            let v = bp.storage[pos];
            if v != w as i32 {
                let set_id = uf_find_set(&mut self.nodes, v as usize);
                node_pool.append(set_id);
            } else {
                self.node_type[w] = BasicBlockClass::SelfLoop;
            }
        }
    }

    fn step_e_process_non_back_preds(
        &mut self,
        w: usize,
        node_pool: &mut SomVector<usize>,
        work_list: &mut SomVector<usize>,
        x: usize,
    ) {
        let x_dfs = self.nodes[x].dfs_number as usize;
        let first = self.non_back_preds[x_dfs].items.first_idx;
        let last = self.non_back_preds[x_dfs].items.last_idx;
        for pos in first..last {
            let i = self.non_back_preds[x_dfs].items.storage[pos] as usize;
            let ydash = uf_find_set(&mut self.nodes, i);
            let ydash_dfs = self.nodes[ydash].dfs_number;
            if !self.is_ancestor(w as i32, ydash_dfs) {
                self.node_type[w] = BasicBlockClass::Irreducible;
                self.non_back_preds[w].add(ydash_dfs);
            } else if ydash_dfs != w as i32 && !node_pool.has_some(|e| e == ydash) {
                work_list.append(ydash);
                node_pool.append(ydash);
            }
        }
    }

    fn set_loop_attributes(&mut self, w: usize, node_pool: &SomVector<usize>, loop_id: usize) {
        self.nodes[w].loop_id = loop_id;
        for pos in node_pool.first_idx..node_pool.last_idx {
            let node = node_pool.storage[pos];
            let node_dfs = self.nodes[node].dfs_number as usize;
            self.header[node_dfs] = w as i32;
            self.nodes[node].parent = w;
            let child_loop = self.nodes[node].loop_id;
            if child_loop != NONE {
                self.lsg.set_parent(child_loop, loop_id);
            } else {
                let bb = self.nodes[node].bb;
                self.lsg.loops[loop_id].basic_blocks.add(bb);
            }
        }
    }

    fn find_loops(&mut self) {
        if self.cfg.start_basic_block == NONE {
            return;
        }
        let size = self.cfg.num_nodes();
        self.number.remove_all();
        self.header.assign_or_resize(size, 0);
        self.node_type.assign_or_resize(size, BasicBlockClass::Top);
        self.last.assign_or_resize(size, 0);

        self.non_back_preds.clear();
        self.back_preds.clear();
        self.nodes.clear();
        self.non_back_preds.reserve(size);
        self.back_preds.reserve(size);
        self.nodes.reserve(size);
        for _ in 0..size {
            self.non_back_preds.push(SomIntSet::new(INITIAL_VECTOR_SIZE));
            self.back_preds.push(SomVector::new(0));
            self.nodes.push(UnionFindNode::new());
        }

        self.init_all_nodes();
        self.identify_edges(size);
        self.header[0] = 0;

        for w in (0..size).rev() {
            let mut node_pool = SomVector::new(0);
            let node_w = self.nodes[w].bb;
            if node_w != NONE {
                self.step_d(w, &mut node_pool);
                let mut work_list = SomVector::new(0);
                node_pool.for_each(|n| work_list.append(n));
                if node_pool.size() != 0 {
                    self.node_type[w] = BasicBlockClass::Reducible;
                }
                while !work_list.is_empty() {
                    let x = work_list.remove_first();
                    let x_dfs = self.nodes[x].dfs_number as usize;
                    if self.non_back_preds[x_dfs].size() > MAX_NON_BACK_PREDS {
                        return;
                    }
                    self.step_e_process_non_back_preds(w, &mut node_pool, &mut work_list, x);
                }
            }
            if node_pool.size() > 0 || self.node_type[w] == BasicBlockClass::SelfLoop {
                let is_reducible = self.node_type[w] != BasicBlockClass::Irreducible;
                let loop_id = self.lsg.create_new_loop(node_w, is_reducible);
                self.set_loop_attributes(w, &node_pool, loop_id);
            }
        }
    }
}

trait VecAssignExt<T: Copy> {
    fn assign_or_resize(&mut self, len: usize, val: T);
}

impl<T: Copy> VecAssignExt<T> for Vec<T> {
    fn assign_or_resize(&mut self, len: usize, val: T) {
        self.clear();
        self.resize(len, val);
    }
}

struct LoopResult {
    num_loops: usize,
    num_nodes: usize,
}

struct LoopTesterApp {
    cfg: ControlFlowGraph,
    lsg: LoopStructureGraph,
}

impl LoopTesterApp {
    fn new() -> Self {
        let mut cfg = ControlFlowGraph::new();
        cfg.create_node(0);
        Self {
            cfg,
            lsg: LoopStructureGraph::new(),
        }
    }

    fn build_diamond(&mut self, start: i32) -> i32 {
        self.cfg.add_edge(start, start + 1);
        self.cfg.add_edge(start, start + 2);
        self.cfg.add_edge(start + 1, start + 3);
        self.cfg.add_edge(start + 2, start + 3);
        start + 3
    }

    fn build_connect(&mut self, start: i32, end: i32) {
        self.cfg.add_edge(start, end);
    }

    fn build_straight(&mut self, start: i32, n: i32) -> i32 {
        for i in 0..n {
            self.build_connect(start + i, start + i + 1);
        }
        start + n
    }

    fn build_base_loop(&mut self, from: i32) -> i32 {
        let header = self.build_straight(from, 1);
        let diamond1 = self.build_diamond(header);
        let d11 = self.build_straight(diamond1, 1);
        let diamond2 = self.build_diamond(d11);
        let mut footer = self.build_straight(diamond2, 1);
        self.build_connect(diamond2, d11);
        self.build_connect(diamond1, header);
        self.build_connect(footer, from);
        footer = self.build_straight(footer, 1);
        footer
    }

    fn construct_simple_cfg(&mut self) {
        self.cfg.create_node(0);
        self.build_base_loop(0);
        self.cfg.create_node(1);
        self.cfg.add_edge(0, 2);
    }

    fn construct_cfg(&mut self, par_loops: i32, ppar_loops: i32, pppar_loops: i32) {
        let mut n = 2;
        for _ in 0..par_loops {
            self.cfg.create_node(n + 1);
            self.build_connect(2, n + 1);
            n += 1;
            for _ in 0..ppar_loops {
                let top = n;
                n = self.build_straight(n, 1);
                for _ in 0..pppar_loops {
                    n = self.build_base_loop(n);
                }
                let bottom = self.build_straight(n, 1);
                self.build_connect(n, top);
                n = bottom;
            }
            self.build_connect(n, 1);
        }
    }

    fn add_dummy_loops(&mut self, num_dummy_loops: i32) {
        for _ in 0..num_dummy_loops {
            let mut finder = HavlakLoopFinder::new(&self.cfg, &mut self.lsg);
            finder.find_loops();
        }
    }

    fn run(
        &mut self,
        num_dummy_loops: i32,
        find_loop_iterations: i32,
        par_loops: i32,
        ppar_loops: i32,
        pppar_loops: i32,
    ) -> LoopResult {
        self.construct_simple_cfg();
        self.add_dummy_loops(num_dummy_loops);
        self.construct_cfg(par_loops, ppar_loops, pppar_loops);
        {
            let mut finder = HavlakLoopFinder::new(&self.cfg, &mut self.lsg);
            finder.find_loops();
        }
        for _ in 0..find_loop_iterations {
            let mut scratch = LoopStructureGraph::new();
            let mut finder = HavlakLoopFinder::new(&self.cfg, &mut scratch);
            finder.find_loops();
        }
        self.lsg.calculate_nesting_level();
        LoopResult {
            num_loops: self.lsg.num_loops(),
            num_nodes: self.cfg.num_nodes(),
        }
    }
}

struct Havlak;

impl Havlak {
    fn verify_counts(res: &LoopResult, inner_iterations: i32) -> bool {
        match inner_iterations {
            15000 => res.num_loops == 46602 && res.num_nodes == 5213,
            1500 => res.num_loops == 6102 && res.num_nodes == 5213,
            150 => res.num_loops == 2052 && res.num_nodes == 5213,
            15 => res.num_loops == 1647 && res.num_nodes == 5213,
            1 => res.num_loops == 1605 && res.num_nodes == 5213,
            _ => {
                eprintln!(
                    "No verification result for {} found; got {}, {}",
                    inner_iterations, res.num_loops, res.num_nodes
                );
                false
            }
        }
    }
}

impl Benchmark for Havlak {
    type Output = ();

    fn benchmark(&mut self) {}
    fn verify_result(&self, _: ()) -> bool {
        false
    }

    fn inner_benchmark_loop(&mut self, inner_iterations: i32) -> bool {
        let mut app = LoopTesterApp::new();
        let res = app.run(inner_iterations, 50, 10, 10, 5);
        Self::verify_counts(&res, inner_iterations)
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Havlak", Havlak, 9, 1, 5, 1)
}
