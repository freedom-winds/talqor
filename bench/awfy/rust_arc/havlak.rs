mod harness;

use harness::Benchmark;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::{Rc, Weak};

const INITIAL_VECTOR_SIZE: usize = 10;
const UNVISITED: i32 = 2147483647;
const MAX_NON_BACK_PREDS: usize = 32 * 1024;

struct SomVector<T> {
    storage: Vec<Option<T>>,
    first_idx: usize,
    last_idx: usize,
}

impl<T: Clone> SomVector<T> {
    fn new(size: usize) -> Self {
        let storage = if size > 0 {
            vec![None; size]
        } else {
            Vec::new()
        };
        Self {
            storage,
            first_idx: 0,
            last_idx: 0,
        }
    }

    fn at(&self, idx: usize) -> Option<T> {
        self.storage.get(idx).cloned().flatten()
    }

    fn at_put(&mut self, idx: usize, val: T) {
        if self.storage.is_empty() {
            self.storage.resize((idx + 1).max(INITIAL_VECTOR_SIZE), None);
        } else if idx >= self.storage.len() {
            let mut new_len = self.storage.len();
            while new_len <= idx {
                new_len *= 2;
            }
            self.storage.resize(new_len, None);
        }
        self.storage[idx] = Some(val);
        if self.last_idx < idx + 1 {
            self.last_idx = idx + 1;
        }
    }

    fn append(&mut self, elem: T) {
        if self.storage.is_empty() {
            self.storage.resize(INITIAL_VECTOR_SIZE, None);
        } else if self.last_idx >= self.storage.len() {
            self.storage.resize(self.storage.len() * 2, None);
        }
        self.storage[self.last_idx] = Some(elem);
        self.last_idx += 1;
    }

    fn is_empty(&self) -> bool {
        self.last_idx == self.first_idx
    }

    fn size(&self) -> usize {
        self.last_idx - self.first_idx
    }

    fn remove_first(&mut self) -> Option<T> {
        if self.is_empty() {
            return None;
        }
        let val = self.storage[self.first_idx].take();
        self.first_idx += 1;
        val
    }

    fn remove_all(&mut self) {
        self.first_idx = 0;
        self.last_idx = 0;
        self.storage.fill(None);
    }

    fn for_each<F: FnMut(&T)>(&self, mut f: F) {
        for i in self.first_idx..self.last_idx {
            if let Some(item) = &self.storage[i] {
                f(item);
            }
        }
    }

    fn has_some<F: FnMut(&T) -> bool>(&self, mut pred: F) -> bool {
        for i in self.first_idx..self.last_idx {
            if let Some(item) = &self.storage[i] {
                if pred(item) {
                    return true;
                }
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
        self.items.has_some(|&it| it == val)
    }

    fn add(&mut self, val: i32) {
        if !self.contains(val) {
            self.items.append(val);
        }
    }
}

type BlockRef = Rc<RefCell<BasicBlock>>;
type BlockWeak = Weak<RefCell<BasicBlock>>;
type EdgeRef = Rc<RefCell<BasicBlockEdge>>;
type LoopRef = Rc<RefCell<SimpleLoop>>;
type LoopWeak = Weak<RefCell<SimpleLoop>>;
type UfRef = Rc<RefCell<UnionFindNode>>;
type UfWeak = Weak<RefCell<UnionFindNode>>;

struct SomIdentitySet<T> {
    items: SomVector<Rc<RefCell<T>>>,
}

impl<T> SomIdentitySet<T> {
    fn new(size: usize) -> Self {
        Self {
            items: SomVector::new(size),
        }
    }

    fn contains(&self, obj: &Rc<RefCell<T>>) -> bool {
        self.items.has_some(|it| Rc::ptr_eq(it, obj))
    }

    fn add(&mut self, obj: Rc<RefCell<T>>) {
        if !self.contains(&obj) {
            self.items.append(obj);
        }
    }
}

struct SomWeakIdentitySet<T> {
    items: SomVector<Weak<RefCell<T>>>,
}

impl<T> SomWeakIdentitySet<T> {
    fn new(size: usize) -> Self {
        Self {
            items: SomVector::new(size),
        }
    }

    fn contains(&self, obj: &Weak<RefCell<T>>) -> bool {
        self.items.has_some(|it| Weak::ptr_eq(it, obj))
    }

    fn add(&mut self, obj: Weak<RefCell<T>>) {
        if !self.contains(&obj) {
            self.items.append(obj);
        }
    }
}

type DictEntryRef = Rc<RefCell<DictEntry>>;

struct DictEntry {
    hash: i32,
    key: BlockWeak,
    value: i32,
    next: Option<DictEntryRef>,
}

struct SomIdentityDict {
    buckets: Vec<Option<DictEntryRef>>,
    size: usize,
}

impl SomIdentityDict {
    fn new(capacity: usize) -> Self {
        Self {
            buckets: vec![None; capacity],
            size: 0,
        }
    }

    fn compute_hash(key: &BlockRef) -> i32 {
        let h = key.borrow().name as u32;
        (h ^ (h >> 16)) as i32
    }

    fn bucket_idx(&self, hash: i32) -> usize {
        ((self.buckets.len() as i32 - 1) & hash) as usize
    }

    fn resize(&mut self) {
        let old_len = self.buckets.len();
        let old_buckets = std::mem::replace(&mut self.buckets, vec![None; old_len * 2]);
        let new_mask = (self.buckets.len() as i32) - 1;
        for (i, head) in old_buckets.into_iter().enumerate() {
            let Some(mut current) = head else {
                continue;
            };
            if current.borrow().next.is_none() {
                let h = current.borrow().hash;
                self.buckets[(h & new_mask) as usize] = Some(current);
            } else {
                let mut lo_head: Option<DictEntryRef> = None;
                let mut lo_tail: Option<DictEntryRef> = None;
                let mut hi_head: Option<DictEntryRef> = None;
                let mut hi_tail: Option<DictEntryRef> = None;
                loop {
                    let next = current.borrow_mut().next.take();
                    let is_lo = (current.borrow().hash & (old_len as i32)) == 0;
                    if is_lo {
                        if let Some(tail) = lo_tail.take() {
                            tail.borrow_mut().next = Some(current.clone());
                        } else {
                            lo_head = Some(current.clone());
                        }
                        lo_tail = Some(current);
                    } else {
                        if let Some(tail) = hi_tail.take() {
                            tail.borrow_mut().next = Some(current.clone());
                        } else {
                            hi_head = Some(current.clone());
                        }
                        hi_tail = Some(current);
                    }
                    match next {
                        Some(n) => current = n,
                        None => break,
                    }
                }
                if lo_tail.is_some() {
                    self.buckets[i] = lo_head;
                }
                if hi_tail.is_some() {
                    self.buckets[i + old_len] = hi_head;
                }
            }
        }
    }

    fn at(&self, key: &BlockRef) -> i32 {
        let hash = Self::compute_hash(key);
        let key_weak = Rc::downgrade(key);
        let mut cursor = self.buckets[self.bucket_idx(hash)].clone();
        while let Some(entry) = cursor {
            let (e_hash, matched, val, next) = {
                let eb = entry.borrow();
                (eb.hash, Weak::ptr_eq(&eb.key, &key_weak), eb.value, eb.next.clone())
            };
            if e_hash == hash && matched {
                return val;
            }
            cursor = next;
        }
        0
    }

    fn at_put(&mut self, key: &BlockRef, value: i32) {
        let hash = Self::compute_hash(key);
        let key_weak = Rc::downgrade(key);
        let idx = self.bucket_idx(hash);
        if self.buckets[idx].is_none() {
            self.buckets[idx] = Some(Rc::new(RefCell::new(DictEntry {
                hash,
                key: key_weak,
                value,
                next: None,
            })));
            self.size += 1;
        } else {
            let mut current = self.buckets[idx].clone().unwrap();
            loop {
                let (matched, next) = {
                    let mut cb = current.borrow_mut();
                    if cb.hash == hash && Weak::ptr_eq(&cb.key, &key_weak) {
                        cb.value = value;
                        return;
                    }
                    (false, cb.next.clone())
                };
                let _ = matched;
                match next {
                    Some(n) => current = n,
                    None => {
                        self.size += 1;
                        current.borrow_mut().next = Some(Rc::new(RefCell::new(DictEntry {
                            hash,
                            key: key_weak,
                            value,
                            next: None,
                        })));
                        break;
                    }
                }
            }
        }
        if self.size > self.buckets.len() {
            self.resize();
        }
    }

    fn remove_all(&mut self) {
        self.buckets.fill(None);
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
    in_edges: SomVector<BlockWeak>,
    out_edges: SomVector<BlockWeak>,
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

    fn add_out_edge(&mut self, to: BlockWeak) {
        self.out_edges.append(to);
    }

    fn add_in_edge(&mut self, from: BlockWeak) {
        self.in_edges.append(from);
    }
}

struct BasicBlockEdge {
    #[allow(dead_code)]
    from: BlockWeak,
    #[allow(dead_code)]
    to: BlockWeak,
}

impl BasicBlockEdge {
    fn new(from: &BlockRef, to: &BlockRef) -> EdgeRef {
        let from_w = Rc::downgrade(from);
        let to_w = Rc::downgrade(to);
        from.borrow_mut().add_out_edge(to_w.clone());
        to.borrow_mut().add_in_edge(from_w.clone());
        Rc::new(RefCell::new(Self {
            from: from_w,
            to: to_w,
        }))
    }
}

struct ControlFlowGraph {
    start_basic_block: Option<BlockWeak>,
    basic_blocks: SomVector<BlockRef>,
    edge_list: SomVector<EdgeRef>,
}

impl ControlFlowGraph {
    fn new() -> Self {
        Self {
            start_basic_block: None,
            basic_blocks: SomVector::new(0),
            edge_list: SomVector::new(0),
        }
    }

    fn create_node(&mut self, name: i32) -> BlockRef {
        let idx = name as usize;
        let node = match self.basic_blocks.at(idx) {
            Some(existing) => existing,
            None => {
                let bb = Rc::new(RefCell::new(BasicBlock::new(name)));
                self.basic_blocks.at_put(idx, bb.clone());
                bb
            }
        };
        if self.num_nodes() == 1 {
            self.start_basic_block = Some(Rc::downgrade(&node));
        }
        node
    }

    fn add_edge(&mut self, from_name: i32, to_name: i32) {
        let from = self.create_node(from_name);
        let to = self.create_node(to_name);
        self.edge_list.append(BasicBlockEdge::new(&from, &to));
    }

    fn num_nodes(&self) -> usize {
        self.basic_blocks.size()
    }
}

struct SimpleLoop {
    #[allow(dead_code)]
    is_reducible: bool,
    parent: Option<LoopWeak>,
    is_root: bool,
    nesting_level: i32,
    depth_level: i32,
    counter: i32,
    basic_blocks: SomWeakIdentitySet<BasicBlock>,
    children: SomIdentitySet<SimpleLoop>,
    #[allow(dead_code)]
    header: Option<BlockWeak>,
}

impl SimpleLoop {
    fn new(bb: Option<BlockWeak>, is_reducible: bool) -> LoopRef {
        let mut basic_blocks = SomWeakIdentitySet::new(INITIAL_VECTOR_SIZE);
        if let Some(ref b) = bb {
            basic_blocks.add(b.clone());
        }
        Rc::new(RefCell::new(Self {
            is_reducible,
            parent: None,
            is_root: false,
            nesting_level: 0,
            depth_level: 0,
            counter: 0,
            basic_blocks,
            children: SomIdentitySet::new(INITIAL_VECTOR_SIZE),
            header: bb,
        }))
    }

    fn add_node(&mut self, bb: BlockWeak) {
        self.basic_blocks.add(bb);
    }

    fn add_child_loop(&mut self, loop_ref: LoopRef) {
        self.children.add(loop_ref);
    }

    fn set_parent(child: &LoopRef, parent: &LoopRef) {
        child.borrow_mut().parent = Some(Rc::downgrade(parent));
        parent.borrow_mut().add_child_loop(child.clone());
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
    loops: SomVector<LoopRef>,
    root: LoopRef,
}

impl LoopStructureGraph {
    fn new() -> Self {
        let root = SimpleLoop::new(None, true);
        root.borrow_mut().set_nesting_level(0);
        root.borrow_mut().counter = 0;
        let mut loops = SomVector::new(0);
        loops.append(root.clone());
        Self {
            loop_counter: 1,
            loops,
            root,
        }
    }

    fn create_new_loop(&mut self, bb: Option<BlockWeak>, is_reducible: bool) -> LoopRef {
        let l = SimpleLoop::new(bb, is_reducible);
        l.borrow_mut().counter = self.loop_counter;
        self.loop_counter += 1;
        self.loops.append(l.clone());
        l
    }

    fn calculate_nesting_level_rec(loop_ref: &LoopRef, depth: i32) {
        loop_ref.borrow_mut().depth_level = depth;
        let children: Vec<LoopRef> = {
            let lb = loop_ref.borrow();
            let mut out = Vec::with_capacity(lb.children.items.size());
            lb.children.items.for_each(|c| out.push(c.clone()));
            out
        };
        for child in children {
            Self::calculate_nesting_level_rec(&child, depth + 1);
            let child_nesting = child.borrow().nesting_level;
            let mut lb = loop_ref.borrow_mut();
            let new_level = lb.nesting_level.max(1 + child_nesting);
            lb.set_nesting_level(new_level);
        }
    }

    fn calculate_nesting_level(&mut self) {
        let root = self.root.clone();
        self.loops.for_each(|loop_ref| {
            let needs_root = {
                let lb = loop_ref.borrow();
                !lb.is_root && lb.parent.is_none()
            };
            if needs_root {
                SimpleLoop::set_parent(loop_ref, &root);
            }
        });
        Self::calculate_nesting_level_rec(&root, 0);
    }

    fn num_loops(&self) -> usize {
        self.loops.size()
    }
}

struct UnionFindNode {
    parent: Option<UfWeak>,
    bb: Option<BlockWeak>,
    dfs_number: i32,
    loop_ref: Option<LoopWeak>,
}

impl UnionFindNode {
    fn new() -> UfRef {
        Rc::new(RefCell::new(Self {
            parent: None,
            bb: None,
            dfs_number: 0,
            loop_ref: None,
        }))
    }

    fn init_node(node: &UfRef, bb: BlockWeak, dfs_num: i32) {
        let mut nb = node.borrow_mut();
        nb.parent = Some(Rc::downgrade(node));
        nb.bb = Some(bb);
        nb.dfs_number = dfs_num;
        nb.loop_ref = None;
    }

    fn find_set(start: &UfRef) -> UfRef {
        let mut node_list = SomVector::new(0);
        let mut node = start.clone();
        loop {
            let parent = node
                .borrow()
                .parent
                .as_ref()
                .and_then(Weak::upgrade)
                .expect("uf parent");
            if Rc::ptr_eq(&node, &parent) {
                break;
            }
            let gp = parent
                .borrow()
                .parent
                .as_ref()
                .and_then(Weak::upgrade)
                .expect("uf grandparent");
            if !Rc::ptr_eq(&parent, &gp) {
                node_list.append(node.clone());
            }
            node = parent;
        }
        let root_weak = Rc::downgrade(&node);
        node_list.for_each(|item| {
            item.borrow_mut().parent = Some(root_weak.clone());
        });
        node
    }

    fn union_with(node: &UfRef, other: &UfRef) {
        node.borrow_mut().parent = Some(Rc::downgrade(other));
    }
}

struct HavlakLoopFinder<'a> {
    cfg: &'a ControlFlowGraph,
    lsg: &'a mut LoopStructureGraph,
    non_back_preds: SomVector<Rc<RefCell<SomIntSet>>>,
    back_preds: SomVector<Rc<RefCell<SomVector<i32>>>>,
    number: SomIdentityDict,
    header: Vec<i32>,
    node_type: Vec<BasicBlockClass>,
    last: Vec<i32>,
    nodes: Vec<UfRef>,
}

impl<'a> HavlakLoopFinder<'a> {
    fn new(cfg: &'a ControlFlowGraph, lsg: &'a mut LoopStructureGraph) -> Self {
        Self {
            cfg,
            lsg,
            non_back_preds: SomVector::new(0),
            back_preds: SomVector::new(0),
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

    fn do_dfs(&mut self, current_node: &BlockRef, current: i32) -> i32 {
        UnionFindNode::init_node(
            &self.nodes[current as usize],
            Rc::downgrade(current_node),
            current,
        );
        self.number.at_put(current_node, current);
        let mut last_id = current;
        let out_count = current_node.borrow().out_edges.size();
        for pos in 0..out_count {
            let target = current_node
                .borrow()
                .out_edges
                .at(pos)
                .and_then(|w| w.upgrade());
            if let Some(t) = target {
                if self.number.at(&t) == UNVISITED {
                    last_id = self.do_dfs(&t, last_id + 1);
                }
            }
        }
        self.last[current as usize] = last_id;
        last_id
    }

    fn init_all_nodes(&mut self) {
        self.cfg.basic_blocks.for_each(|bb| {
            self.number.at_put(bb, UNVISITED);
        });
        if let Some(start) = self
            .cfg
            .start_basic_block
            .as_ref()
            .and_then(Weak::upgrade)
        {
            self.do_dfs(&start, 0);
        }
    }

    fn process_edges(&mut self, node_w: &BlockRef, w: i32) {
        let num_pred = node_w.borrow().get_num_pred();
        if num_pred == 0 {
            return;
        }
        for pos in 0..num_pred {
            let pred = node_w
                .borrow()
                .in_edges
                .at(pos)
                .and_then(|pw| pw.upgrade());
            if let Some(node_v) = pred {
                let v = self.number.at(&node_v);
                if v != UNVISITED {
                    if self.is_ancestor(w, v) {
                        self.back_preds
                            .at(w as usize)
                            .unwrap()
                            .borrow_mut()
                            .append(v);
                    } else {
                        self.non_back_preds
                            .at(w as usize)
                            .unwrap()
                            .borrow_mut()
                            .add(v);
                    }
                }
            }
        }
    }

    fn identify_edges(&mut self, size: usize) {
        for w in 0..size {
            self.header[w] = 0;
            self.node_type[w] = BasicBlockClass::NonHeader;
            let node_w = self.nodes[w].borrow().bb.as_ref().and_then(Weak::upgrade);
            match node_w {
                None => self.node_type[w] = BasicBlockClass::Dead,
                Some(bb) => self.process_edges(&bb, w as i32),
            }
        }
    }

    fn step_d(&mut self, w: usize, node_pool: &mut SomVector<UfRef>) {
        let bp_ref = self.back_preds.at(w).unwrap();
        let bp_len = bp_ref.borrow().size();
        for pos in 0..bp_len {
            let v = bp_ref.borrow().at(pos).unwrap();
            if v != w as i32 {
                let root = UnionFindNode::find_set(&self.nodes[v as usize]);
                node_pool.append(root);
            } else {
                self.node_type[w] = BasicBlockClass::SelfLoop;
            }
        }
    }

    fn step_e_process_non_back_preds(
        &mut self,
        w: usize,
        node_pool: &mut SomVector<UfRef>,
        work_list: &mut SomVector<UfRef>,
        x: &UfRef,
    ) {
        let x_dfs = x.borrow().dfs_number as usize;
        let x_nbp = self.non_back_preds.at(x_dfs).unwrap();
        let len = x_nbp.borrow().size();
        for pos in 0..len {
            let i = x_nbp.borrow().items.at(pos).unwrap() as usize;
            let ydash = UnionFindNode::find_set(&self.nodes[i]);
            let ydash_dfs = ydash.borrow().dfs_number;
            if !self.is_ancestor(w as i32, ydash_dfs) {
                self.node_type[w] = BasicBlockClass::Irreducible;
                self.non_back_preds
                    .at(w)
                    .unwrap()
                    .borrow_mut()
                    .add(ydash_dfs);
            } else if ydash_dfs != w as i32
                && !node_pool.has_some(|e| Rc::ptr_eq(e, &ydash))
            {
                work_list.append(ydash.clone());
                node_pool.append(ydash);
            }
        }
    }

    fn set_loop_attributes(&mut self, w: usize, node_pool: &SomVector<UfRef>, loop_ref: &LoopRef) {
        let w_node = self.nodes[w].clone();
        w_node.borrow_mut().loop_ref = Some(Rc::downgrade(loop_ref));
        node_pool.for_each(|node| {
            let (node_dfs, child_loop_w, bb_w) = {
                let nb = node.borrow();
                (nb.dfs_number as usize, nb.loop_ref.clone(), nb.bb.clone())
            };
            self.header[node_dfs] = w as i32;
            UnionFindNode::union_with(node, &w_node);
            if let Some(child_loop) = child_loop_w.and_then(|lw| lw.upgrade()) {
                SimpleLoop::set_parent(&child_loop, loop_ref);
            } else if let Some(bb) = bb_w {
                loop_ref.borrow_mut().add_node(bb);
            }
        });
    }

    fn find_loops(&mut self) {
        if self.cfg.start_basic_block.is_none() {
            return;
        }
        let size = self.cfg.num_nodes();
        self.non_back_preds.remove_all();
        self.back_preds.remove_all();
        self.number.remove_all();
        self.header.clear();
        self.header.resize(size, 0);
        self.node_type.clear();
        self.node_type.resize(size, BasicBlockClass::Top);
        self.last.clear();
        self.last.resize(size, 0);
        self.nodes.clear();
        self.nodes.reserve(size);

        for _ in 0..size {
            self.non_back_preds
                .append(Rc::new(RefCell::new(SomIntSet::new(INITIAL_VECTOR_SIZE))));
            self.back_preds
                .append(Rc::new(RefCell::new(SomVector::new(0))));
            self.nodes.push(UnionFindNode::new());
        }

        self.init_all_nodes();
        self.identify_edges(size);
        self.header[0] = 0;

        for w in (0..size).rev() {
            let mut node_pool = SomVector::new(0);
            let node_w = self.nodes[w].borrow().bb.clone();
            if node_w.is_some() {
                self.step_d(w, &mut node_pool);
                let mut work_list = SomVector::new(0);
                node_pool.for_each(|n| work_list.append(n.clone()));
                if node_pool.size() != 0 {
                    self.node_type[w] = BasicBlockClass::Reducible;
                }
                while !work_list.is_empty() {
                    let x = work_list.remove_first().unwrap();
                    let x_dfs = x.borrow().dfs_number as usize;
                    if self.non_back_preds.at(x_dfs).unwrap().borrow().size() > MAX_NON_BACK_PREDS {
                        return;
                    }
                    self.step_e_process_non_back_preds(w, &mut node_pool, &mut work_list, &x);
                }
            }
            if node_pool.size() > 0 || self.node_type[w] == BasicBlockClass::SelfLoop {
                let is_reducible = self.node_type[w] != BasicBlockClass::Irreducible;
                let loop_ref = self.lsg.create_new_loop(node_w, is_reducible);
                self.set_loop_attributes(w, &node_pool, &loop_ref);
            }
        }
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
