# Official AWFY Python Havlak benchmark (loop recognition; inner=1 -> 1605 loops, 5213 nodes).
from enum import Enum
import sys

from harness import Benchmark

sys.setrecursionlimit(1500)

_INITIAL_SIZE = 10
_UNVISITED = 2_147_483_647
_MAXNONBACKPREDS = 32 * 1024


class _Vector:
    def __init__(self, size=0):
        self._storage = None if size == 0 else [None] * size
        self._first_idx = 0
        self._last_idx = 0

    def at(self, idx):
        if self._storage is None or idx >= len(self._storage):
            return None
        return self._storage[idx]

    def at_put(self, idx, val):
        if self._storage is None:
            self._storage = [None] * max(idx + 1, _INITIAL_SIZE)
        elif idx >= len(self._storage):
            new_length = len(self._storage)
            while new_length <= idx:
                new_length *= 2
            new_storage = [None] * new_length
            for i in range(len(self._storage)):
                new_storage[i] = self._storage[i]
            self._storage = new_storage
        self._storage[idx] = val
        if self._last_idx < idx + 1:
            self._last_idx = idx + 1

    def append(self, elem):
        if self._storage is None:
            self._storage = [None] * _INITIAL_SIZE
        elif self._last_idx >= len(self._storage):
            new_storage = [None] * (2 * len(self._storage))
            for i in range(len(self._storage)):
                new_storage[i] = self._storage[i]
            self._storage = new_storage
        self._storage[self._last_idx] = elem
        self._last_idx += 1

    def is_empty(self):
        return self._last_idx == self._first_idx

    def for_each(self, fn):
        for i in range(self._first_idx, self._last_idx):
            fn(self._storage[i])

    def has_some(self, fn):
        for i in range(self._first_idx, self._last_idx):
            if fn(self._storage[i]):
                return True
        return False

    def remove_first(self):
        if self.is_empty():
            return None
        self._first_idx += 1
        return self._storage[self._first_idx - 1]

    def remove_all(self):
        self._first_idx = 0
        self._last_idx = 0
        if self._storage is not None:
            self._storage = [None] * len(self._storage)

    def size(self):
        return self._last_idx - self._first_idx


class _Set:
    def __init__(self, size=_INITIAL_SIZE):
        self._items = _Vector(size)

    def size(self):
        return self._items.size()

    def for_each(self, block):
        self._items.for_each(block)

    def has_some(self, block):
        return self._items.has_some(block)

    def add(self, obj):
        if not self.contains(obj):
            self._items.append(obj)

    def contains(self, obj):
        return self.has_some(lambda it: it == obj)


class _IdentitySet(_Set):
    def contains(self, obj):
        return self.has_some(lambda it: it is obj)


class _IdEntry:
    def __init__(self, hash_, key, value, next_):
        self.hash = hash_
        self.key = key
        self.value = value
        self.next = next_

    def match(self, hash_, key):
        return self.hash == hash_ and self.key is key


def _hash_key(key):
    if key is None:
        return 0
    h = key.custom_hash()
    return h ^ (h >> 16)


class _IdentityDictionary:
    def __init__(self, size=16):
        self._buckets = [None] * size
        self._size = 0

    def _get_bucket_idx(self, hash_):
        return (len(self._buckets) - 1) & hash_

    def at(self, key):
        hash_ = _hash_key(key)
        e = self._buckets[self._get_bucket_idx(hash_)]
        while e is not None:
            if e.match(hash_, key):
                return e.value
            e = e.next
        return None

    def at_put(self, key, value):
        hash_ = _hash_key(key)
        i = self._get_bucket_idx(hash_)
        current = self._buckets[i]
        if current is None:
            self._buckets[i] = _IdEntry(hash_, key, value, None)
            self._size += 1
        else:
            while True:
                if current.match(hash_, key):
                    current.value = value
                    return
                if current.next is None:
                    self._size += 1
                    current.next = _IdEntry(hash_, key, value, None)
                    break
                current = current.next
        if self._size > len(self._buckets):
            self._resize()

    def _resize(self):
        old_storage = self._buckets
        self._buckets = [None] * (len(old_storage) * 2)
        old_len = len(old_storage)
        new_mask = len(self._buckets) - 1
        for i in range(old_len):
            current = old_storage[i]
            if current is None:
                continue
            old_storage[i] = None
            if current.next is None:
                self._buckets[current.hash & new_mask] = current
            else:
                lo_head = lo_tail = hi_head = hi_tail = None
                while current is not None:
                    if (current.hash & old_len) == 0:
                        if lo_tail is None:
                            lo_head = current
                        else:
                            lo_tail.next = current
                        lo_tail = current
                    else:
                        if hi_tail is None:
                            hi_head = current
                        else:
                            hi_tail.next = current
                        hi_tail = current
                    current = current.next
                if lo_tail is not None:
                    lo_tail.next = None
                    self._buckets[i] = lo_head
                if hi_tail is not None:
                    hi_tail.next = None
                    self._buckets[i + old_len] = hi_head

    def remove_all(self):
        self._buckets = [None] * len(self._buckets)
        self._size = 0


class Havlak(Benchmark):
    def inner_benchmark_loop(self, inner_iterations):
        return self._verify_result(
            _LoopTesterApp().main(inner_iterations, 50, 10, 10, 5), inner_iterations
        )

    @staticmethod
    def _verify_result(result, inner_iterations):
        if inner_iterations == 15_000:
            return result[0] == 46_602 and result[1] == 5213
        if inner_iterations == 1_500:
            return result[0] == 6_102 and result[1] == 5213
        if inner_iterations == 150:
            return result[0] == 2_052 and result[1] == 5213
        if inner_iterations == 15:
            return result[0] == 1_647 and result[1] == 5213
        if inner_iterations == 1:
            return result[0] == 1_605 and result[1] == 5213
        print("No verification result for " + str(inner_iterations) + " found")
        print("Result is: " + str(result[0]) + ", " + str(result[1]))
        return False

    def benchmark(self):
        raise Exception("should not be reached")

    def verify_result(self, result):
        raise Exception("should not be reached")


class _BasicBlock:
    def __init__(self, name):
        self._name = name
        self.in_edges = _Vector(2)
        self.out_edges = _Vector(2)

    def get_num_pred(self):
        return self.in_edges.size()

    def add_out_edge(self, to):
        self.out_edges.append(to)

    def add_in_edge(self, from_):
        self.in_edges.append(from_)

    def custom_hash(self):
        return self._name


class _BasicBlockEdge:
    def __init__(self, cfg, from_name, to_name):
        self._from = cfg.create_node(from_name)
        self._to = cfg.create_node(to_name)
        self._from.add_out_edge(self._to)
        self._to.add_in_edge(self._from)
        cfg.add_edge(self)


class _ControlFlowGraph:
    def __init__(self):
        self.start_basic_block = None
        self.basic_blocks = _Vector()
        self._edge_list = _Vector()

    def create_node(self, name):
        if self.basic_blocks.at(name):
            node = self.basic_blocks.at(name)
        else:
            node = _BasicBlock(name)
            self.basic_blocks.at_put(name, node)
        if self.num_nodes() == 1:
            self.start_basic_block = node
        return node

    def add_edge(self, edge):
        self._edge_list.append(edge)

    def num_nodes(self):
        return self.basic_blocks.size()


class _LoopStructureGraph:
    def __init__(self):
        self._loop_counter = 0
        self._loops = _Vector()
        self._root = _SimpleLoop(None, True)
        self._root.set_nesting_level(0)
        self._root.counter = self._loop_counter
        self._loop_counter += 1
        self._loops.append(self._root)

    def create_new_loop(self, bb, is_reducible):
        loop = _SimpleLoop(bb, is_reducible)
        loop.counter = self._loop_counter
        self._loop_counter += 1
        self._loops.append(loop)
        return loop

    def calculate_nesting_level(self):
        def each(liter):
            if not liter.is_root and liter.parent is None:
                liter.set_parent(self._root)

        self._loops.for_each(each)
        self._calculate_nesting_level_rec(self._root, 0)

    def _calculate_nesting_level_rec(self, loop, depth):
        loop.depth_level = depth

        def each(liter):
            self._calculate_nesting_level_rec(liter, depth + 1)
            loop.set_nesting_level(max(loop.nesting_level, 1 + liter.nesting_level))

        loop.children.for_each(each)

    def num_loops(self):
        return self._loops.size()


class _SimpleLoop:
    def __init__(self, bb, is_reducible):
        self._is_reducible = is_reducible
        self.parent = None
        self.is_root = False
        self.nesting_level = 0
        self.depth_level = 0
        self.counter = 0
        self._basic_blocks = _IdentitySet()
        self.children = _IdentitySet()
        if bb is not None:
            self._basic_blocks.add(bb)
        self._header = bb

    def add_node(self, bb):
        self._basic_blocks.add(bb)

    def add_child_loop(self, loop):
        self.children.add(loop)

    def set_parent(self, parent):
        self.parent = parent
        self.parent.add_child_loop(self)

    def set_nesting_level(self, level):
        self.nesting_level = level
        if level == 0:
            self.is_root = True


class _UnionFindNode:
    def __init__(self):
        self.parent = None
        self.bb = None
        self.dfs_number = 0
        self.loop = None

    def init_node(self, bb, dfs_number):
        self.parent = self
        self.bb = bb
        self.dfs_number = dfs_number
        self.loop = None

    def find_set(self):
        node_list = _Vector()
        node = self
        while node is not node.parent:
            if node.parent is not node.parent.parent:
                node_list.append(node)
            node = node.parent
        node_list.for_each(lambda i: i.union(node))
        return node

    def union(self, other):
        self.parent = other


class _LoopTesterApp:
    def __init__(self):
        self._cfg = _ControlFlowGraph()
        self._lsg = _LoopStructureGraph()
        self._cfg.create_node(0)

    def _build_diamond(self, start):
        bb0 = start
        _BasicBlockEdge(self._cfg, bb0, bb0 + 1)
        _BasicBlockEdge(self._cfg, bb0, bb0 + 2)
        _BasicBlockEdge(self._cfg, bb0 + 1, bb0 + 3)
        _BasicBlockEdge(self._cfg, bb0 + 2, bb0 + 3)
        return bb0 + 3

    def _build_connect(self, start, end_):
        _BasicBlockEdge(self._cfg, start, end_)

    def _build_straight(self, start, n):
        for i in range(n):
            self._build_connect(start + i, start + i + 1)
        return start + n

    def _build_base_loop(self, from_):
        header = self._build_straight(from_, 1)
        diamond1 = self._build_diamond(header)
        d11 = self._build_straight(diamond1, 1)
        diamond2 = self._build_diamond(d11)
        footer = self._build_straight(diamond2, 1)
        self._build_connect(diamond2, d11)
        self._build_connect(diamond1, header)
        self._build_connect(footer, from_)
        footer = self._build_straight(footer, 1)
        return footer

    def main(self, num_dummy_loops, find_loop_iterations, par_loops, ppar_loops, pppar_loops):
        self._construct_simple_cfg()
        self._add_dummy_loops(num_dummy_loops)
        self._construct_cfg(par_loops, ppar_loops, pppar_loops)
        self._find_loops(self._lsg)
        for _ in range(find_loop_iterations):
            self._find_loops(_LoopStructureGraph())
        self._lsg.calculate_nesting_level()
        return [self._lsg.num_loops(), self._cfg.num_nodes()]

    def _construct_cfg(self, par_loops, ppar_loops, pppar_loops):
        n = 2
        for _ in range(par_loops):
            self._cfg.create_node(n + 1)
            self._build_connect(2, n + 1)
            n += 1
            for _ in range(ppar_loops):
                top = n
                n = self._build_straight(n, 1)
                for _ in range(pppar_loops):
                    n = self._build_base_loop(n)
                bottom = self._build_straight(n, 1)
                self._build_connect(n, top)
                n = bottom
            self._build_connect(n, 1)

    def _add_dummy_loops(self, num_dummy_loops):
        for _ in range(num_dummy_loops):
            self._find_loops(self._lsg)

    def _find_loops(self, loop_structure):
        _HavlakLoopFinder(self._cfg, loop_structure).find_loops()

    def _construct_simple_cfg(self):
        self._cfg.create_node(0)
        self._build_base_loop(0)
        self._cfg.create_node(1)
        _BasicBlockEdge(self._cfg, 0, 2)


class _BasicBlockClass(Enum):
    BB_TOP = 0
    BB_NONHEADER = 1
    BB_REDUCIBLE = 2
    BB_SELF = 3
    BB_IRREDUCIBLE = 4
    BB_DEAD = 5
    BB_LAST = 6


class _HavlakLoopFinder:
    def __init__(self, cfg, lsg):
        self._cfg = cfg
        self._lsg = lsg
        self._non_back_preds = _Vector()
        self._back_preds = _Vector()
        self._number = _IdentityDictionary()
        self._max_size = 0
        self._header = None
        self._type = None
        self._last = None
        self._nodes = None

    def _is_ancestor(self, w, v):
        return w <= v <= self._last[w]

    def _do_dfs(self, current_node, current):
        self._nodes[current].init_node(current_node, current)
        self._number.at_put(current_node, current)
        last_id = current

        def each(target):
            nonlocal last_id
            if self._number.at(target) == _UNVISITED:
                last_id = self._do_dfs(target, last_id + 1)

        current_node.out_edges.for_each(each)
        self._last[current] = last_id
        return last_id

    def _init_all_nodes(self):
        self._cfg.basic_blocks.for_each(lambda bb: self._number.at_put(bb, _UNVISITED))
        self._do_dfs(self._cfg.start_basic_block, 0)

    def _identify_edges(self, size):
        for w in range(size):
            self._header[w] = 0
            self._type[w] = _BasicBlockClass.BB_NONHEADER
            node_w = self._nodes[w].bb
            if node_w is None:
                self._type[w] = _BasicBlockClass.BB_DEAD
            else:
                self._process_edges(node_w, w)

    def _process_edges(self, node_w, w):
        if node_w.get_num_pred() > 0:

            def each(node_v):
                v = self._number.at(node_v)
                if v != _UNVISITED:
                    if self._is_ancestor(w, v):
                        self._back_preds.at(w).append(v)
                    else:
                        self._non_back_preds.at(w).add(v)

            node_w.in_edges.for_each(each)

    def find_loops(self):
        if self._cfg.start_basic_block is None:
            return
        size = self._cfg.num_nodes()
        self._non_back_preds.remove_all()
        self._back_preds.remove_all()
        self._number.remove_all()

        if size > self._max_size:
            self._header = [0] * size
            self._type = [None] * size
            self._last = [0] * size
            self._nodes = [None] * size
            self._max_size = size

        for i in range(size):
            self._non_back_preds.append(_Set())
            self._back_preds.append(_Vector())
            self._nodes[i] = _UnionFindNode()

        self._init_all_nodes()
        self._identify_edges(size)
        self._header[0] = 0

        for w in range(size - 1, -1, -1):
            node_pool = _Vector()
            node_w = self._nodes[w].bb
            if node_w is not None:
                self._step_d(w, node_pool)
                work_list = _Vector()
                node_pool.for_each(work_list.append)
                if node_pool.size() != 0:
                    self._type[w] = _BasicBlockClass.BB_REDUCIBLE
                while not work_list.is_empty():
                    x = work_list.remove_first()
                    if self._non_back_preds.at(x.dfs_number).size() > _MAXNONBACKPREDS:
                        return
                    self._step_e_process_non_back_preds(w, node_pool, work_list, x)

            if node_pool.size() > 0 or self._type[w] == _BasicBlockClass.BB_SELF:
                loop = self._lsg.create_new_loop(
                    node_w, self._type[w] != _BasicBlockClass.BB_IRREDUCIBLE
                )
                self._set_loop_attributes(w, node_pool, loop)

    def _step_e_process_non_back_preds(self, w, node_pool, work_list, x):
        def each(i):
            y = self._nodes[i]
            ydash = y.find_set()
            if not self._is_ancestor(w, ydash.dfs_number):
                self._type[w] = _BasicBlockClass.BB_IRREDUCIBLE
                self._non_back_preds.at(w).add(ydash.dfs_number)
            elif ydash.dfs_number != w:
                if not node_pool.has_some(lambda e: e == ydash):
                    work_list.append(ydash)
                    node_pool.append(ydash)

        self._non_back_preds.at(x.dfs_number).for_each(each)

    def _set_loop_attributes(self, w, node_pool, loop):
        self._nodes[w].loop = loop

        def each(node):
            self._header[node.dfs_number] = w
            node.union(self._nodes[w])
            if node.loop is not None:
                node.loop.set_parent(loop)
            else:
                loop.add_node(node.bb)

        node_pool.for_each(each)

    def _step_d(self, w, node_pool):
        def each(v):
            if v != w:
                node_pool.append(self._nodes[v].find_set())
            else:
                self._type[w] = _BasicBlockClass.BB_SELF

        self._back_preds.at(w).for_each(each)


# === AWFY HARNESS ===
if __name__ == "__main__":
    from harness import run_benchmark

    run_benchmark("Havlak", Havlak, 5, 1, 5, 1)
