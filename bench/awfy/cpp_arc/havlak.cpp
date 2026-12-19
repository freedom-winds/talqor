/* AWFY C++17 ARC (shared_ptr/weak_ptr) Havlak benchmark (checksum = true). */
#include <algorithm>
#include <any>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

#include "harness.h"

namespace {

constexpr int32_t kInitialVectorSize = 10;
constexpr int32_t kUnvisited = 2147483647;
constexpr int32_t kMaxNonBackPreds = 32 * 1024;

template <typename T>
class SomVector {
 private:
  std::vector<T> storage_;
  int32_t first_idx_{0};
  int32_t last_idx_{0};

 public:
  explicit SomVector(int32_t size = 0) {
    if (size > 0) {
      storage_.resize(static_cast<size_t>(size));
    }
  }

  T at(int32_t idx) const {
    if (idx < 0 || static_cast<size_t>(idx) >= storage_.size()) {
      return T{};
    }
    return storage_[static_cast<size_t>(idx)];
  }

  void at_put(int32_t idx, T val) {
    if (storage_.empty()) {
      storage_.resize(static_cast<size_t>(std::max(idx + 1, kInitialVectorSize)));
    } else if (static_cast<size_t>(idx) >= storage_.size()) {
      size_t new_len = storage_.size();
      while (new_len <= static_cast<size_t>(idx)) {
        new_len *= 2;
      }
      storage_.resize(new_len);
    }
    storage_[static_cast<size_t>(idx)] = std::move(val);
    if (last_idx_ < idx + 1) {
      last_idx_ = idx + 1;
    }
  }

  void append(T elem) {
    if (storage_.empty()) {
      storage_.resize(static_cast<size_t>(kInitialVectorSize));
    } else if (static_cast<size_t>(last_idx_) >= storage_.size()) {
      storage_.resize(storage_.size() * 2);
    }
    storage_[static_cast<size_t>(last_idx_)] = std::move(elem);
    last_idx_ += 1;
  }

  bool is_empty() const { return last_idx_ == first_idx_; }
  int32_t size() const { return last_idx_ - first_idx_; }

  T remove_first() {
    if (is_empty()) {
      return T{};
    }
    first_idx_ += 1;
    return storage_[static_cast<size_t>(first_idx_ - 1)];
  }

  void remove_all() {
    first_idx_ = 0;
    last_idx_ = 0;
    std::fill(storage_.begin(), storage_.end(), T{});
  }

  template <typename Fn>
  void for_each(Fn&& fn) const {
    for (int32_t i = first_idx_; i < last_idx_; i += 1) {
      fn(storage_[static_cast<size_t>(i)]);
    }
  }

  template <typename Pred>
  bool has_some(Pred&& pred) const {
    for (int32_t i = first_idx_; i < last_idx_; i += 1) {
      if (pred(storage_[static_cast<size_t>(i)])) {
        return true;
      }
    }
    return false;
  }
};

class SomIntSet {
 private:
  SomVector<int32_t> items_;

 public:
  explicit SomIntSet(int32_t size = kInitialVectorSize) : items_(size) {}

  int32_t size() const { return items_.size(); }

  bool contains(int32_t val) const {
    return items_.has_some([val](int32_t it) { return it == val; });
  }

  void add(int32_t val) {
    if (!contains(val)) {
      items_.append(val);
    }
  }

  template <typename Fn>
  void for_each(Fn&& fn) const {
    items_.for_each(std::forward<Fn>(fn));
  }
};

template <typename T>
class SomIdentitySet {
 private:
  SomVector<std::weak_ptr<T>> items_;

 public:
  explicit SomIdentitySet(int32_t size = kInitialVectorSize) : items_(size) {}

  bool contains(const std::shared_ptr<T>& obj) const {
    return items_.has_some([&obj](const std::weak_ptr<T>& it) {
      return it.lock().get() == obj.get();
    });
  }

  void add(const std::shared_ptr<T>& obj) {
    if (!contains(obj)) {
      items_.append(obj);
    }
  }

  template <typename Fn>
  void for_each(Fn&& fn) const {
    items_.for_each([&fn](const std::weak_ptr<T>& w) {
      auto locked = w.lock();
      if (locked) {
        fn(locked);
      }
    });
  }
};

template <typename K, typename V>
class SomIdentityDict {
 private:
  struct Entry {
    int32_t hash;
    std::weak_ptr<K> key;
    V value;
    std::shared_ptr<Entry> next;
  };

  std::vector<std::shared_ptr<Entry>> buckets_;
  int32_t size_{0};

  static int32_t compute_hash(const std::shared_ptr<K>& key) {
    if (!key) {
      return 0;
    }
    const uint32_t h = static_cast<uint32_t>(key->custom_hash());
    return static_cast<int32_t>(h ^ (h >> 16));
  }

  size_t bucket_idx(int32_t hash) const {
    return static_cast<size_t>((static_cast<int32_t>(buckets_.size()) - 1) & hash);
  }

  void resize() {
    const size_t old_len = buckets_.size();
    std::vector<std::shared_ptr<Entry>> old_buckets = std::move(buckets_);
    buckets_.assign(old_len * 2, nullptr);
    const int32_t new_mask = static_cast<int32_t>(buckets_.size()) - 1;
    for (size_t i = 0; i < old_len; i += 1) {
      std::shared_ptr<Entry> current = old_buckets[i];
      if (!current) {
        continue;
      }
      if (!current->next) {
        buckets_[static_cast<size_t>(current->hash & new_mask)] = current;
      } else {
        std::shared_ptr<Entry> lo_head;
        std::shared_ptr<Entry> lo_tail;
        std::shared_ptr<Entry> hi_head;
        std::shared_ptr<Entry> hi_tail;
        while (current) {
          std::shared_ptr<Entry> nxt = current->next;
          if ((current->hash & static_cast<int32_t>(old_len)) == 0) {
            if (!lo_tail) {
              lo_head = current;
            } else {
              lo_tail->next = current;
            }
            lo_tail = current;
          } else {
            if (!hi_tail) {
              hi_head = current;
            } else {
              hi_tail->next = current;
            }
            hi_tail = current;
          }
          current = nxt;
        }
        if (lo_tail) {
          lo_tail->next.reset();
          buckets_[i] = lo_head;
        }
        if (hi_tail) {
          hi_tail->next.reset();
          buckets_[i + old_len] = hi_head;
        }
      }
    }
  }

 public:
  explicit SomIdentityDict(size_t capacity = 16) : buckets_(capacity, nullptr) {}

  V at(const std::shared_ptr<K>& key) const {
    const int32_t hash = compute_hash(key);
    auto e = buckets_[bucket_idx(hash)];
    while (e) {
      if (e->hash == hash && e->key.lock().get() == key.get()) {
        return e->value;
      }
      e = e->next;
    }
    return V{};
  }

  void at_put(const std::shared_ptr<K>& key, V value) {
    const int32_t hash = compute_hash(key);
    const size_t idx = bucket_idx(hash);
    auto current = buckets_[idx];
    if (!current) {
      buckets_[idx] = std::make_shared<Entry>(Entry{hash, key, value, nullptr});
      size_ += 1;
    } else {
      while (true) {
        if (current->hash == hash && current->key.lock().get() == key.get()) {
          current->value = value;
          return;
        }
        if (!current->next) {
          size_ += 1;
          current->next = std::make_shared<Entry>(Entry{hash, key, value, nullptr});
          break;
        }
        current = current->next;
      }
    }
    if (size_ > static_cast<int32_t>(buckets_.size())) {
      resize();
    }
  }

  void remove_all() {
    std::fill(buckets_.begin(), buckets_.end(), nullptr);
    size_ = 0;
  }
};

enum class BasicBlockClass {
  Top = 0,
  NonHeader = 1,
  Reducible = 2,
  Self = 3,
  Irreducible = 4,
  Dead = 5,
  Last = 6,
};

class BasicBlock {
 public:
  int32_t name;
  // Weak edges break CFG strong cycles (ControlFlowGraph owns all BasicBlocks).
  SomVector<std::weak_ptr<BasicBlock>> in_edges;
  SomVector<std::weak_ptr<BasicBlock>> out_edges;

  explicit BasicBlock(int32_t bb_name)
      : name(bb_name), in_edges(2), out_edges(2) {}

  int32_t get_num_pred() const { return in_edges.size(); }
  void add_out_edge(const std::shared_ptr<BasicBlock>& to) { out_edges.append(to); }
  void add_in_edge(const std::shared_ptr<BasicBlock>& from) { in_edges.append(from); }
  int32_t custom_hash() const { return name; }
};

class BasicBlockEdge {
 public:
  std::weak_ptr<BasicBlock> from;
  std::weak_ptr<BasicBlock> to;

  BasicBlockEdge(const std::shared_ptr<BasicBlock>& f, const std::shared_ptr<BasicBlock>& t)
      : from(f), to(t) {
    f->add_out_edge(t);
    t->add_in_edge(f);
  }
};

class ControlFlowGraph {
 public:
  std::shared_ptr<BasicBlock> start_basic_block;
  SomVector<std::shared_ptr<BasicBlock>> basic_blocks;
  SomVector<std::shared_ptr<BasicBlockEdge>> edge_list;

  std::shared_ptr<BasicBlock> create_node(int32_t name) {
    auto node = basic_blocks.at(name);
    if (!node) {
      node = std::make_shared<BasicBlock>(name);
      basic_blocks.at_put(name, node);
    }
    if (num_nodes() == 1) {
      start_basic_block = node;
    }
    return node;
  }

  void add_edge(int32_t from_name, int32_t to_name) {
    auto from = create_node(from_name);
    auto to = create_node(to_name);
    edge_list.append(std::make_shared<BasicBlockEdge>(from, to));
  }

  int32_t num_nodes() const { return basic_blocks.size(); }
};

class SimpleLoop : public std::enable_shared_from_this<SimpleLoop> {
 public:
  bool is_reducible;
  std::weak_ptr<SimpleLoop> parent;
  bool is_root{false};
  int32_t nesting_level{0};
  int32_t depth_level{0};
  int32_t counter{0};
  SomIdentitySet<BasicBlock> basic_blocks;
  SomIdentitySet<SimpleLoop> children;
  std::weak_ptr<BasicBlock> header;

  SimpleLoop(const std::shared_ptr<BasicBlock>& bb, bool reducible)
      : is_reducible(reducible), header(bb) {
    if (bb) {
      basic_blocks.add(bb);
    }
  }

  void add_node(const std::shared_ptr<BasicBlock>& bb) { basic_blocks.add(bb); }
  void add_child_loop(const std::shared_ptr<SimpleLoop>& loop) { children.add(loop); }

  void set_parent(const std::shared_ptr<SimpleLoop>& p) {
    parent = p;
    p->add_child_loop(shared_from_this());
  }

  void set_nesting_level(int32_t level) {
    nesting_level = level;
    if (level == 0) {
      is_root = true;
    }
  }
};

class LoopStructureGraph {
 private:
  int32_t loop_counter_{0};
  SomVector<std::shared_ptr<SimpleLoop>> loops_;
  std::shared_ptr<SimpleLoop> root_;

  void calculate_nesting_level_rec(const std::shared_ptr<SimpleLoop>& loop, int32_t depth) {
    loop->depth_level = depth;
    loop->children.for_each([&](const std::shared_ptr<SimpleLoop>& child) {
      calculate_nesting_level_rec(child, depth + 1);
      loop->set_nesting_level(
          std::max(loop->nesting_level, 1 + child->nesting_level));
    });
  }

 public:
  LoopStructureGraph() {
    root_ = std::make_shared<SimpleLoop>(nullptr, true);
    root_->set_nesting_level(0);
    root_->counter = loop_counter_;
    loop_counter_ += 1;
    loops_.append(root_);
  }

  std::shared_ptr<SimpleLoop> create_new_loop(
      const std::shared_ptr<BasicBlock>& bb, bool is_reducible) {
    auto loop = std::make_shared<SimpleLoop>(bb, is_reducible);
    loop->counter = loop_counter_;
    loop_counter_ += 1;
    loops_.append(loop);
    return loop;
  }

  void calculate_nesting_level() {
    loops_.for_each([&](const std::shared_ptr<SimpleLoop>& loop) {
      if (!loop->is_root && loop->parent.expired()) {
        loop->set_parent(root_);
      }
    });
    calculate_nesting_level_rec(root_, 0);
  }

  int32_t num_loops() const { return loops_.size(); }
};

class UnionFindNode : public std::enable_shared_from_this<UnionFindNode> {
 public:
  // Weak parent prevents self-loop ref cycle (node->parent == node).
  std::weak_ptr<UnionFindNode> parent;
  std::weak_ptr<BasicBlock> bb;
  int32_t dfs_number{0};
  std::weak_ptr<SimpleLoop> loop;

  void init_node(const std::shared_ptr<BasicBlock>& block, int32_t dfs_num) {
    parent = shared_from_this();
    bb = block;
    dfs_number = dfs_num;
    loop.reset();
  }

  std::shared_ptr<UnionFindNode> find_set() {
    SomVector<std::shared_ptr<UnionFindNode>> node_list;
    std::shared_ptr<UnionFindNode> node = shared_from_this();
    while (true) {
      auto p = node->parent.lock();
      if (!p || p.get() == node.get()) {
        break;
      }
      auto pp = p->parent.lock();
      if (pp && pp.get() != p.get()) {
        node_list.append(node);
      }
      node = p;
    }
    node_list.for_each([&](const std::shared_ptr<UnionFindNode>& item) {
      item->union_with(node);
    });
    return node;
  }

  void union_with(const std::shared_ptr<UnionFindNode>& other) { parent = other; }
};

class HavlakLoopFinder {
 private:
  ControlFlowGraph& cfg_;
  LoopStructureGraph& lsg_;
  SomVector<std::shared_ptr<SomIntSet>> non_back_preds_;
  SomVector<std::shared_ptr<SomVector<int32_t>>> back_preds_;
  SomIdentityDict<BasicBlock, int32_t> number_;
  int32_t max_size_{0};
  std::vector<int32_t> header_;
  std::vector<BasicBlockClass> type_;
  std::vector<int32_t> last_;
  std::vector<std::shared_ptr<UnionFindNode>> nodes_;

  bool is_ancestor(int32_t w, int32_t v) const {
    return w <= v && v <= last_[static_cast<size_t>(w)];
  }

  int32_t do_dfs(const std::shared_ptr<BasicBlock>& current_node, int32_t current) {
    nodes_[static_cast<size_t>(current)]->init_node(current_node, current);
    number_.at_put(current_node, current);
    int32_t last_id = current;
    current_node->out_edges.for_each([&](const std::weak_ptr<BasicBlock>& wt) {
      auto target = wt.lock();
      if (target && number_.at(target) == kUnvisited) {
        last_id = do_dfs(target, last_id + 1);
      }
    });
    last_[static_cast<size_t>(current)] = last_id;
    return last_id;
  }

  void init_all_nodes() {
    cfg_.basic_blocks.for_each([&](const std::shared_ptr<BasicBlock>& bb) {
      if (bb) {
        number_.at_put(bb, kUnvisited);
      }
    });
    do_dfs(cfg_.start_basic_block, 0);
  }

  void process_edges(const std::shared_ptr<BasicBlock>& node_w, int32_t w) {
    if (node_w->get_num_pred() <= 0) {
      return;
    }
    node_w->in_edges.for_each([&](const std::weak_ptr<BasicBlock>& wv) {
      auto node_v = wv.lock();
      if (!node_v) {
        return;
      }
      const int32_t v = number_.at(node_v);
      if (v != kUnvisited) {
        if (is_ancestor(w, v)) {
          back_preds_.at(w)->append(v);
        } else {
          non_back_preds_.at(w)->add(v);
        }
      }
    });
  }

  void identify_edges(int32_t size) {
    for (int32_t w = 0; w < size; w += 1) {
      header_[static_cast<size_t>(w)] = 0;
      type_[static_cast<size_t>(w)] = BasicBlockClass::NonHeader;
      auto node_w = nodes_[static_cast<size_t>(w)]->bb.lock();
      if (!node_w) {
        type_[static_cast<size_t>(w)] = BasicBlockClass::Dead;
      } else {
        process_edges(node_w, w);
      }
    }
  }

  void step_d(int32_t w, SomVector<std::shared_ptr<UnionFindNode>>& node_pool) {
    back_preds_.at(w)->for_each([&](int32_t v) {
      if (v != w) {
        node_pool.append(nodes_[static_cast<size_t>(v)]->find_set());
      } else {
        type_[static_cast<size_t>(w)] = BasicBlockClass::Self;
      }
    });
  }

  void step_e_process_non_back_preds(
      int32_t w,
      SomVector<std::shared_ptr<UnionFindNode>>& node_pool,
      SomVector<std::shared_ptr<UnionFindNode>>& work_list,
      const std::shared_ptr<UnionFindNode>& x) {
    non_back_preds_.at(x->dfs_number)->for_each([&](int32_t i) {
      auto y = nodes_[static_cast<size_t>(i)];
      auto ydash = y->find_set();
      if (!is_ancestor(w, ydash->dfs_number)) {
        type_[static_cast<size_t>(w)] = BasicBlockClass::Irreducible;
        non_back_preds_.at(w)->add(ydash->dfs_number);
      } else if (ydash->dfs_number != w) {
        if (!node_pool.has_some([&ydash](const std::shared_ptr<UnionFindNode>& e) {
              return e.get() == ydash.get();
            })) {
          work_list.append(ydash);
          node_pool.append(ydash);
        }
      }
    });
  }

  void set_loop_attributes(
      int32_t w,
      SomVector<std::shared_ptr<UnionFindNode>>& node_pool,
      const std::shared_ptr<SimpleLoop>& loop) {
    nodes_[static_cast<size_t>(w)]->loop = loop;
    node_pool.for_each([&](const std::shared_ptr<UnionFindNode>& node) {
      header_[static_cast<size_t>(node->dfs_number)] = w;
      node->union_with(nodes_[static_cast<size_t>(w)]);
      auto node_loop = node->loop.lock();
      if (node_loop) {
        node_loop->set_parent(loop);
      } else {
        auto bb = node->bb.lock();
        if (bb) {
          loop->add_node(bb);
        }
      }
    });
  }

 public:
  HavlakLoopFinder(ControlFlowGraph& cfg, LoopStructureGraph& lsg)
      : cfg_(cfg), lsg_(lsg) {}

  void find_loops() {
    if (!cfg_.start_basic_block) {
      return;
    }
    const int32_t size = cfg_.num_nodes();
    non_back_preds_.remove_all();
    back_preds_.remove_all();
    number_.remove_all();

    if (size > max_size_) {
      header_.assign(static_cast<size_t>(size), 0);
      type_.assign(static_cast<size_t>(size), BasicBlockClass::Top);
      last_.assign(static_cast<size_t>(size), 0);
      nodes_.assign(static_cast<size_t>(size), nullptr);
      max_size_ = size;
    }

    for (int32_t i = 0; i < size; i += 1) {
      non_back_preds_.append(std::make_shared<SomIntSet>());
      back_preds_.append(std::make_shared<SomVector<int32_t>>());
      nodes_[static_cast<size_t>(i)] = std::make_shared<UnionFindNode>();
    }

    init_all_nodes();
    identify_edges(size);
    header_[0] = 0;

    for (int32_t w = size - 1; w >= 0; w -= 1) {
      SomVector<std::shared_ptr<UnionFindNode>> node_pool;
      auto node_w = nodes_[static_cast<size_t>(w)]->bb.lock();
      if (node_w) {
        step_d(w, node_pool);
        SomVector<std::shared_ptr<UnionFindNode>> work_list;
        node_pool.for_each([&](const std::shared_ptr<UnionFindNode>& n) {
          work_list.append(n);
        });
        if (node_pool.size() != 0) {
          type_[static_cast<size_t>(w)] = BasicBlockClass::Reducible;
        }
        while (!work_list.is_empty()) {
          auto x = work_list.remove_first();
          if (non_back_preds_.at(x->dfs_number)->size() > kMaxNonBackPreds) {
            return;
          }
          step_e_process_non_back_preds(w, node_pool, work_list, x);
        }
      }
      if (node_pool.size() > 0 ||
          type_[static_cast<size_t>(w)] == BasicBlockClass::Self) {
        auto loop = lsg_.create_new_loop(
            node_w,
            type_[static_cast<size_t>(w)] != BasicBlockClass::Irreducible);
        set_loop_attributes(w, node_pool, loop);
      }
    }
  }
};

struct LoopResult {
  int32_t num_loops;
  int32_t num_nodes;
};

class LoopTesterApp {
 private:
  ControlFlowGraph cfg_;
  LoopStructureGraph lsg_;

  int32_t build_diamond(int32_t start) {
    cfg_.add_edge(start, start + 1);
    cfg_.add_edge(start, start + 2);
    cfg_.add_edge(start + 1, start + 3);
    cfg_.add_edge(start + 2, start + 3);
    return start + 3;
  }

  void build_connect(int32_t start, int32_t end) { cfg_.add_edge(start, end); }

  int32_t build_straight(int32_t start, int32_t n) {
    for (int32_t i = 0; i < n; i += 1) {
      build_connect(start + i, start + i + 1);
    }
    return start + n;
  }

  int32_t build_base_loop(int32_t from) {
    const int32_t header = build_straight(from, 1);
    const int32_t diamond1 = build_diamond(header);
    const int32_t d11 = build_straight(diamond1, 1);
    const int32_t diamond2 = build_diamond(d11);
    int32_t footer = build_straight(diamond2, 1);
    build_connect(diamond2, d11);
    build_connect(diamond1, header);
    build_connect(footer, from);
    footer = build_straight(footer, 1);
    return footer;
  }

  void construct_simple_cfg() {
    cfg_.create_node(0);
    build_base_loop(0);
    cfg_.create_node(1);
    cfg_.add_edge(0, 2);
  }

  void construct_cfg(int32_t par_loops, int32_t ppar_loops, int32_t pppar_loops) {
    int32_t n = 2;
    for (int32_t p = 0; p < par_loops; p += 1) {
      cfg_.create_node(n + 1);
      build_connect(2, n + 1);
      n += 1;
      for (int32_t pp = 0; pp < ppar_loops; pp += 1) {
        const int32_t top = n;
        n = build_straight(n, 1);
        for (int32_t ppp = 0; ppp < pppar_loops; ppp += 1) {
          n = build_base_loop(n);
        }
        const int32_t bottom = build_straight(n, 1);
        build_connect(n, top);
        n = bottom;
      }
      build_connect(n, 1);
    }
  }

  void find_loops(LoopStructureGraph& loop_structure) {
    HavlakLoopFinder finder(cfg_, loop_structure);
    finder.find_loops();
  }

  void add_dummy_loops(int32_t num_dummy_loops) {
    for (int32_t i = 0; i < num_dummy_loops; i += 1) {
      find_loops(lsg_);
    }
  }

 public:
  LoopTesterApp() { cfg_.create_node(0); }

  LoopResult run(
      int32_t num_dummy_loops,
      int32_t find_loop_iterations,
      int32_t par_loops,
      int32_t ppar_loops,
      int32_t pppar_loops) {
    construct_simple_cfg();
    add_dummy_loops(num_dummy_loops);
    construct_cfg(par_loops, ppar_loops, pppar_loops);
    find_loops(lsg_);
    for (int32_t i = 0; i < find_loop_iterations; i += 1) {
      LoopStructureGraph scratch;
      find_loops(scratch);
    }
    lsg_.calculate_nesting_level();
    return LoopResult{lsg_.num_loops(), cfg_.num_nodes()};
  }
};

}  // namespace

class Havlak final : public Benchmark {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) override {
    LoopTesterApp app;
    const LoopResult res = app.run(inner_iterations, 50, 10, 10, 5);
    return verify_counts(res, inner_iterations);
  }

  std::any benchmark() override {
    throw std::logic_error("should not be reached");
  }

  bool verify_result(std::any) override {
    throw std::logic_error("should not be reached");
  }

 private:
  static bool verify_counts(const LoopResult& res, int32_t inner_iterations) {
    if (inner_iterations == 15000) {
      return res.num_loops == 46602 && res.num_nodes == 5213;
    }
    if (inner_iterations == 1500) {
      return res.num_loops == 6102 && res.num_nodes == 5213;
    }
    if (inner_iterations == 150) {
      return res.num_loops == 2052 && res.num_nodes == 5213;
    }
    if (inner_iterations == 15) {
      return res.num_loops == 1647 && res.num_nodes == 5213;
    }
    if (inner_iterations == 1) {
      return res.num_loops == 1605 && res.num_nodes == 5213;
    }
    std::cerr << "No verification result for " << inner_iterations
              << " found; got " << res.num_loops << ", " << res.num_nodes << "\n";
    return false;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Havlak>("Havlak", argc, argv, 9, 1, 5, 1);
}
