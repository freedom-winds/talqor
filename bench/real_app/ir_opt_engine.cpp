// Milestone 4D(1): C++17 reference baseline matching `ir_opt_engine.tq` bit-for-bit.
// Domain: SSA Compiler IR Optimization & Incremental CFG/Dominator/GVN Rewriting Engine.
//
// Ownership model parity: uses `std::shared_ptr` + `std::weak_ptr` mirroring Talqor's
// ARC + weak references. Because C++ `std::shared_ptr` lacks a built-in cycle collector,
// evicted functions and dropped modules call `teardown_func()` / `teardown_module()` to
// break strong internal cycles explicitly (zero memory leaks) after severing live cross-edges.
//
// Build:
//   G:\Programs\LLVM\bin\clang++.exe -O2 -std=c++17 -Wall -Wextra -Werror ir_opt_engine.cpp -o ir_opt_cpp.exe
//
// CLI arguments:
//   arg 1: samples        (default 3)
//   arg 2: warmup         (default 1)
//   arg 3: target_nodes N (default 10000)
//   arg 4: rho_write_pct  (0..100, default 50)
//   arg 5: survival_pct   (0..100, default 50)
//   arg 6: epochs         (default 4)

#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr int64_t MASK30 = 1073741823LL;
constexpr int64_t MASK31 = 2147483647LL;
constexpr int64_t INF_POS = 1073741820LL;

constexpr int64_t OP_CONST = 1;
constexpr int64_t OP_PARAM = 2;
constexpr int64_t OP_PHI = 3;
constexpr int64_t OP_ADD = 4;
constexpr int64_t OP_SUB = 5;
constexpr int64_t OP_MUL = 6;
constexpr int64_t OP_SHL = 7;
constexpr int64_t OP_AND = 8;
constexpr int64_t OP_XOR = 9;
constexpr int64_t OP_CMP = 10;
constexpr int64_t OP_LOAD = 11;
constexpr int64_t OP_STORE = 12;
constexpr int64_t OP_CALL = 13;
constexpr int64_t OP_JMP = 14;
constexpr int64_t OP_BR_COND = 15;
constexpr int64_t OP_RET = 16;

constexpr int64_t BB_ENTRY = 1;
constexpr int64_t BB_EXIT = 2;
constexpr int64_t BB_HEADER = 4;
constexpr int64_t BB_LATCH = 8;
constexpr int64_t BB_DEAD = 16;
constexpr int64_t BB_SPLIT = 32;
constexpr int64_t BB_COLD = 64;
constexpr int64_t BB_IRRED = 128;

constexpr int64_t INST_DEAD = 1;
constexpr int64_t INST_PURE = 2;
constexpr int64_t INST_HOISTED = 4;
constexpr int64_t INST_PHI = 8;
constexpr int64_t INST_TERM = 16;
constexpr int64_t INST_COMM = 32;
constexpr int64_t INST_PINNED = 64;

constexpr int64_t TY_I32 = 1;
constexpr int64_t TY_I64 = 2;
constexpr int64_t TY_BOOL = 3;

int64_t now_ns() {
    auto now = std::chrono::steady_clock::now().time_since_epoch();
    return std::chrono::duration_cast<std::chrono::nanoseconds>(now).count();
}

void giveup(const std::string& msg) {
    std::cerr << msg << "\n";
    std::exit(1);
}

struct SourceSpan {
    int64_t file_id;
    int64_t line;
    int64_t col;
    int64_t length;

    int64_t hash_mix() const {
        int64_t h = (file_id * 131 + line) & MASK30;
        h = (h * 37 + col) & MASK30;
        h = (h * 17 + length) & MASK30;
        return h;
    }

    SourceSpan merge(const SourceSpan& other) const {
        int64_t min_line = (other.line < line) ? other.line : line;
        int64_t max_len = (other.length > length) ? other.length : length;
        return SourceSpan{file_id, min_line, col, max_len};
    }
};

struct CostMetrics {
    int64_t est_cycles;
    int64_t code_size;
    int64_t reg_pressure;
    int64_t loop_depth;

    CostMetrics add(const CostMetrics& other) const {
        int64_t max_reg = (other.reg_pressure > reg_pressure) ? other.reg_pressure : reg_pressure;
        int64_t max_depth = (other.loop_depth > loop_depth) ? other.loop_depth : loop_depth;
        return CostMetrics{
            (est_cycles + other.est_cycles) & MASK30,
            (code_size + other.code_size) & MASK30,
            max_reg,
            max_depth,
        };
    }

    int64_t weighted_cost() const {
        int64_t scale = 1 + loop_depth * 3;
        return ((est_cycles * scale) + code_size * 2 + reg_pressure) & MASK30;
    }
};

struct LoopStats {
    int64_t headers;
    int64_t back_edges;
    int64_t nested_loops;
    int64_t hoisted_insts;

    int64_t checksum() const {
        int64_t h = (headers * 17 + back_edges * 31) & MASK30;
        h = (h + nested_loops * 53 + hoisted_insts * 97) & MASK30;
        return h;
    }
};

struct PassStats {
    int64_t folded;
    int64_t gvn_dedup;
    int64_t jump_threaded;
    int64_t blocks_split;
    int64_t dead_pruned;
    int64_t licm_hoisted;
    int64_t dce_removed;
    int64_t cfg_rewires;
    int64_t blocks_evicted;
    int64_t funcs_rebuilt;
    int64_t dom_iters;
    int64_t irred_edges;

    int64_t checksum() const {
        int64_t h = (folded * 7 + gvn_dedup * 13) & MASK30;
        h = (h + jump_threaded * 19 + blocks_split * 23) & MASK30;
        h = (h + dead_pruned * 29 + licm_hoisted * 37) & MASK30;
        h = (h + dce_removed * 41 + cfg_rewires * 43) & MASK30;
        h = (h + blocks_evicted * 47 + funcs_rebuilt * 53) & MASK30;
        h = (h + dom_iters * 59 + irred_edges * 61) & MASK30;
        return h;
    }
};

int64_t bit_xor(int64_t a, int64_t b) {
    return (a | b) - (a & b);
}

int64_t mix_hash(int64_t acc, int64_t val) {
    int64_t v = val & MASK30;
    int64_t h = (bit_xor(acc, v) * 265443576LL) & MASK30;
    h = (bit_xor(h, h >> 11) + v + 1315423911LL) & MASK30;
    return h;
}

int64_t clamp_int(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

struct Rng {
    int64_t state;

    explicit Rng(int64_t seed) {
        state = seed & MASK31;
        if (state == 0) state = 123456789LL;
    }

    int64_t next_raw() {
        state = ((state * 1664525LL) + 1013904223LL) & MASK31;
        return state;
    }

    int64_t next_mod(int64_t m) {
        if (m <= 1) return 0;
        return next_raw() % m;
    }

    int64_t next_range(int64_t lo, int64_t hi) {
        if (hi <= lo) return lo;
        return lo + next_mod(hi - lo + 1);
    }

    bool chance(int64_t pct) {
        if (pct <= 0) return false;
        if (pct >= 100) return true;
        return next_mod(100) < pct;
    }
};

struct StatsBox {
    int64_t headers = 0;
    int64_t back_edges = 0;
    int64_t nested_loops = 0;
    int64_t hoisted_insts = 0;
    int64_t folded = 0;
    int64_t gvn_dedup = 0;
    int64_t jump_threaded = 0;
    int64_t blocks_split = 0;
    int64_t dead_pruned = 0;
    int64_t licm_hoisted = 0;
    int64_t dce_removed = 0;
    int64_t cfg_rewires = 0;
    int64_t blocks_evicted = 0;
    int64_t funcs_rebuilt = 0;
    int64_t dom_iters = 0;
    int64_t irred_edges = 0;
    int64_t node_count_est = 0;
    int64_t gvn_hits_dry = 0;
    int64_t licm_hits_dry = 0;
    int64_t dce_hits_dry = 0;

    LoopStats snapshot_loops() const {
        return LoopStats{headers, back_edges, nested_loops, hoisted_insts};
    }

    PassStats snapshot_passes() const {
        return PassStats{
            folded,
            gvn_dedup,
            jump_threaded,
            blocks_split,
            dead_pruned,
            licm_hoisted,
            dce_removed,
            cfg_rewires,
            blocks_evicted,
            funcs_rebuilt,
            dom_iters,
            irred_edges,
        };
    }
};

struct IrModule;
struct IrGlobal;
struct IrFunc;
struct BasicBlock;
struct IrInst;
struct LoopNode;

struct IrModule {
    int64_t name_id;
    int64_t epoch = 0;
    int64_t next_func_id = 1;
    int64_t next_block_id = 1;
    int64_t next_inst_id = 1;
    int64_t next_loop_id = 1;
    int64_t next_global_id = 1;
    std::vector<std::shared_ptr<IrFunc>> funcs;
    std::vector<std::shared_ptr<IrGlobal>> globals;
    int64_t call_edges = 0;

    explicit IrModule(int64_t name_id_) : name_id(name_id_) {}
};

struct IrGlobal {
    int64_t id;
    int64_t sym_hash;
    int64_t size_bytes;
    bool is_const;
    std::weak_ptr<IrFunc> owner_func;
    std::shared_ptr<IrInst> init_inst;

    IrGlobal(int64_t id_, int64_t sym_hash_, int64_t size_bytes_, bool is_const_)
        : id(id_), sym_hash(sym_hash_), size_bytes(size_bytes_), is_const(is_const_) {}
};

struct IrFunc {
    int64_t id;
    int64_t name_hash;
    int64_t epoch_born;
    bool is_hot;
    int64_t next_local_bb = 0;
    std::shared_ptr<BasicBlock> entry;
    std::vector<std::shared_ptr<BasicBlock>> blocks;
    std::vector<std::shared_ptr<LoopNode>> loop_trees;
    std::weak_ptr<IrModule> module_ref;
    std::vector<std::shared_ptr<IrFunc>> callees;
    std::vector<std::shared_ptr<IrFunc>> callers;
    CostMetrics summary_cost{0, 0, 0, 0};

    IrFunc(int64_t id_, int64_t name_hash_, int64_t epoch_born_, bool is_hot_)
        : id(id_), name_hash(name_hash_), epoch_born(epoch_born_), is_hot(is_hot_) {}
};

struct BasicBlock {
    int64_t id;
    int64_t func_id;
    int64_t local_idx;
    int64_t epoch;
    int64_t rpo_order = -1;
    int64_t flags;
    int64_t loop_depth = 0;
    int64_t idom_idx = -1;
    int64_t dom_depth = 0;
    int64_t freq_weight = 1;
    int64_t visit_stamp = 0;
    SourceSpan span;
    CostMetrics cost{0, 0, 1, 0};
    std::vector<std::shared_ptr<BasicBlock>> preds;
    std::vector<std::shared_ptr<BasicBlock>> succs;
    std::vector<std::shared_ptr<IrInst>> insts;
    std::vector<std::shared_ptr<BasicBlock>> dom_children;
    std::vector<std::shared_ptr<BasicBlock>> phi_inputs;
    std::weak_ptr<BasicBlock> idom;
    std::weak_ptr<LoopNode> loop_owner;
    std::weak_ptr<IrFunc> parent_func;

    BasicBlock(
        int64_t id_,
        int64_t func_id_,
        int64_t local_idx_,
        int64_t epoch_,
        int64_t flags_,
        SourceSpan span_)
        : id(id_),
          func_id(func_id_),
          local_idx(local_idx_),
          epoch(epoch_),
          flags(flags_),
          span(span_) {}
};

struct IrInst {
    int64_t id;
    int64_t opcode;
    int64_t const_val;
    int64_t value_num;
    int64_t type_tag;
    int64_t flags;
    SourceSpan span;
    CostMetrics cost;
    std::weak_ptr<BasicBlock> parent_block;
    std::vector<std::shared_ptr<IrInst>> operands;
    std::vector<std::shared_ptr<IrInst>> users;
    std::shared_ptr<BasicBlock> target_block;
    std::shared_ptr<BasicBlock> alt_block;

    IrInst(
        int64_t id_,
        int64_t opcode_,
        int64_t const_val_,
        int64_t type_tag_,
        int64_t flags_,
        SourceSpan span_,
        CostMetrics cost_)
        : id(id_),
          opcode(opcode_),
          const_val(const_val_),
          value_num(id_),
          type_tag(type_tag_),
          flags(flags_),
          span(span_),
          cost(cost_) {}
};

struct LoopNode {
    int64_t id;
    int64_t depth;
    int64_t trip_hint;
    bool is_reducible;
    std::shared_ptr<BasicBlock> header;
    std::weak_ptr<LoopNode> parent_loop;
    std::vector<std::shared_ptr<LoopNode>> children;
    std::vector<std::shared_ptr<BasicBlock>> blocks;
    std::vector<std::shared_ptr<BasicBlock>> back_edges_from;

    LoopNode(int64_t id_, int64_t depth_, int64_t trip_hint_, bool is_reducible_)
        : id(id_), depth(depth_), trip_hint(trip_hint_), is_reducible(is_reducible_) {}
};

// Explicit internal cycle breaker for C++17 `shared_ptr` reclamation (parity with Talqor CC).
void teardown_func(const std::shared_ptr<IrFunc>& func) {
    for (auto& ln : func->loop_trees) {
        ln->header.reset();
        ln->parent_loop.reset();
        ln->children.clear();
        ln->blocks.clear();
        ln->back_edges_from.clear();
    }
    func->loop_trees.clear();
    for (auto& bb : func->blocks) {
        for (auto& inst : bb->insts) {
            inst->operands.clear();
            inst->users.clear();
            inst->target_block.reset();
            inst->alt_block.reset();
            inst->parent_block.reset();
        }
        bb->insts.clear();
        bb->preds.clear();
        bb->succs.clear();
        bb->dom_children.clear();
        bb->phi_inputs.clear();
        bb->idom.reset();
        bb->loop_owner.reset();
        bb->parent_func.reset();
    }
    func->blocks.clear();
    func->entry.reset();
    func->callees.clear();
    func->callers.clear();
    func->module_ref.reset();
}

void teardown_module(const std::shared_ptr<IrModule>& module) {
    for (auto& g : module->globals) {
        g->owner_func.reset();
        g->init_inst.reset();
    }
    module->globals.clear();
    for (auto& f : module->funcs) {
        teardown_func(f);
    }
    module->funcs.clear();
}

CostMetrics opcode_cost(int64_t op) {
    if (op == OP_CONST || op == OP_PARAM) return CostMetrics{1, 1, 1, 0};
    if (op == OP_PHI) return CostMetrics{0, 1, 2, 0};
    if (op == OP_MUL || op == OP_LOAD || op == OP_STORE) return CostMetrics{4, 3, 2, 0};
    if (op == OP_CALL) return CostMetrics{8, 5, 4, 0};
    if (op == OP_BR_COND || op == OP_JMP || op == OP_RET) return CostMetrics{2, 2, 1, 0};
    return CostMetrics{1, 2, 1, 0};
}

int64_t opcode_flags(int64_t op) {
    if (op == OP_CONST || op == OP_PARAM) return INST_PURE;
    if (op == OP_PHI) return INST_PHI | INST_PINNED;
    if (op == OP_ADD || op == OP_MUL || op == OP_AND || op == OP_XOR) return INST_PURE | INST_COMM;
    if (op == OP_SUB || op == OP_SHL || op == OP_CMP) return INST_PURE;
    if (op == OP_LOAD || op == OP_STORE || op == OP_CALL) return INST_PINNED;
    if (op == OP_JMP || op == OP_BR_COND || op == OP_RET) return INST_TERM | INST_PINNED;
    return 0;
}

template <typename T>
bool list_has(const std::vector<std::shared_ptr<T>>& xs, const std::shared_ptr<T>& target) {
    for (const auto& item : xs) {
        if (item.get() == target.get()) return true;
    }
    return false;
}

template <typename T>
std::vector<std::shared_ptr<T>> list_remove(
    const std::vector<std::shared_ptr<T>>& xs,
    const std::shared_ptr<T>& target) {
    std::vector<std::shared_ptr<T>> out;
    out.reserve(xs.size());
    for (const auto& item : xs) {
        if (item.get() != target.get()) out.push_back(item);
    }
    return out;
}

void list_replace_bb(
    std::vector<std::shared_ptr<BasicBlock>>& xs,
    const std::shared_ptr<BasicBlock>& old_bb,
    const std::shared_ptr<BasicBlock>& new_bb) {
    for (auto& item : xs) {
        if (item.get() == old_bb.get()) item = new_bb;
    }
}

void connect_cfg(const std::shared_ptr<BasicBlock>& from_bb, const std::shared_ptr<BasicBlock>& to_bb) {
    if (!list_has(from_bb->succs, to_bb)) from_bb->succs.push_back(to_bb);
    if (!list_has(to_bb->preds, from_bb)) to_bb->preds.push_back(from_bb);
}

void disconnect_cfg(const std::shared_ptr<BasicBlock>& from_bb, const std::shared_ptr<BasicBlock>& to_bb) {
    from_bb->succs = list_remove(from_bb->succs, to_bb);
    to_bb->preds = list_remove(to_bb->preds, from_bb);
}

void add_def_use(const std::shared_ptr<IrInst>& user, const std::shared_ptr<IrInst>& op) {
    user->operands.push_back(op);
    if (!list_has(op->users, user)) op->users.push_back(user);
}

void unlink_operand_edges(const std::shared_ptr<IrInst>& inst) {
    for (const auto& op : inst->operands) {
        op->users = list_remove(op->users, inst);
    }
    inst->operands.clear();
}

int64_t replace_all_uses(const std::shared_ptr<IrInst>& old_inst, const std::shared_ptr<IrInst>& new_inst) {
    if (old_inst.get() == new_inst.get()) return 0;
    auto old_users = old_inst->users;
    int64_t rewired = 0;
    for (const auto& u : old_users) {
        if (u.get() == new_inst.get()) continue;
        bool changed = false;
        for (auto& op : u->operands) {
            if (op.get() == old_inst.get()) {
                op = new_inst;
                changed = true;
                rewired += 1;
            }
        }
        if (changed && !list_has(new_inst->users, u)) {
            new_inst->users.push_back(u);
        }
    }
    old_inst->users.clear();
    return rewired;
}

std::shared_ptr<BasicBlock> make_block(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<IrFunc>& func,
    int64_t flags,
    int64_t line) {
    int64_t bid = module->next_block_id++;
    int64_t local_idx = func->next_local_bb++;
    SourceSpan span{(func->id % 16) + 1, line, (local_idx * 4) & 255, 4};
    auto bb = std::make_shared<BasicBlock>(bid, func->id, local_idx, module->epoch, flags, span);
    bb->parent_func = func;
    func->blocks.push_back(bb);
    return bb;
}

std::shared_ptr<IrInst> make_inst(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<BasicBlock>& bb,
    int64_t opcode,
    int64_t const_val,
    int64_t type_tag,
    int64_t line) {
    int64_t iid = module->next_inst_id++;
    SourceSpan span{(bb->func_id % 16) + 1, line, (iid * 3) & 255, 2};
    CostMetrics cost = opcode_cost(opcode);
    int64_t flags = opcode_flags(opcode);
    auto inst = std::make_shared<IrInst>(iid, opcode, const_val, type_tag, flags, span, cost);
    inst->parent_block = bb;
    bb->insts.push_back(inst);
    bb->cost = bb->cost.add(cost);
    return inst;
}

std::shared_ptr<IrInst> get_terminator(const std::shared_ptr<BasicBlock>& bb) {
    if (bb->insts.empty()) return nullptr;
    auto& last = bb->insts.back();
    if ((last->flags & INST_TERM) != 0) return last;
    return nullptr;
}

std::shared_ptr<IrInst> emit_jmp(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<BasicBlock>& from_bb,
    const std::shared_ptr<BasicBlock>& target,
    int64_t line) {
    auto t = make_inst(module, from_bb, OP_JMP, 0, TY_I32, line);
    t->target_block = target;
    connect_cfg(from_bb, target);
    return t;
}

std::shared_ptr<IrInst> emit_br_cond(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<BasicBlock>& from_bb,
    const std::shared_ptr<IrInst>& cond,
    const std::shared_ptr<BasicBlock>& true_bb,
    const std::shared_ptr<BasicBlock>& false_bb,
    int64_t line) {
    auto t = make_inst(module, from_bb, OP_BR_COND, 0, TY_BOOL, line);
    add_def_use(t, cond);
    t->target_block = true_bb;
    t->alt_block = false_bb;
    connect_cfg(from_bb, true_bb);
    connect_cfg(from_bb, false_bb);
    return t;
}

std::shared_ptr<IrInst> emit_ret(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<BasicBlock>& bb,
    const std::shared_ptr<IrInst>& val,
    int64_t line) {
    auto t = make_inst(module, bb, OP_RET, 0, TY_I64, line);
    add_def_use(t, val);
    return t;
}

void reindex_blocks(const std::shared_ptr<IrFunc>& func) {
    int64_t n = static_cast<int64_t>(func->blocks.size());
    for (int64_t i = 0; i < n; ++i) {
        func->blocks[static_cast<size_t>(i)]->local_idx = i;
    }
    func->next_local_bb = n;
}

std::shared_ptr<IrInst> emit_block_compute(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<BasicBlock>& bb,
    const std::shared_ptr<IrInst>& seed_a,
    const std::shared_ptr<IrInst>& seed_b,
    const std::shared_ptr<IrInst>& c_zero,
    const std::shared_ptr<IrInst>& c_one,
    Rng& rng,
    int64_t line_base,
    bool allow_gvn_dup) {
    auto x1 = make_inst(module, bb, OP_ADD, 0, TY_I64, line_base);
    add_def_use(x1, seed_a);
    add_def_use(x1, seed_b);

    auto x2 = x1;
    int64_t kind = rng.next_mod(5);
    if (kind == 0) {
        x2 = make_inst(module, bb, OP_ADD, 0, TY_I64, line_base + 1);
        add_def_use(x2, x1);
        add_def_use(x2, c_zero);
    } else if (kind == 1) {
        x2 = make_inst(module, bb, OP_MUL, 0, TY_I64, line_base + 1);
        add_def_use(x2, x1);
        add_def_use(x2, c_one);
    } else if (kind == 2) {
        auto k1 = make_inst(module, bb, OP_CONST, rng.next_range(1, 31), TY_I64, line_base + 1);
        auto k2 = make_inst(module, bb, OP_CONST, rng.next_range(2, 17), TY_I64, line_base + 2);
        auto fold = make_inst(module, bb, OP_ADD, 0, TY_I64, line_base + 3);
        add_def_use(fold, k1);
        add_def_use(fold, k2);
        x2 = make_inst(module, bb, OP_XOR, 0, TY_I64, line_base + 4);
        add_def_use(x2, x1);
        add_def_use(x2, fold);
    } else if (kind == 3) {
        auto z = make_inst(module, bb, OP_XOR, 0, TY_I64, line_base + 1);
        add_def_use(z, x1);
        add_def_use(z, x1);
        x2 = make_inst(module, bb, OP_ADD, 0, TY_I64, line_base + 2);
        add_def_use(x2, seed_a);
        add_def_use(x2, z);
    } else {
        x2 = make_inst(module, bb, OP_ADD, 0, TY_I64, line_base + 1);
        if (allow_gvn_dup) {
            add_def_use(x2, seed_b);
            add_def_use(x2, seed_a);
        } else {
            add_def_use(x2, x1);
            add_def_use(x2, seed_b);
        }
    }

    if (rng.chance(25)) {
        auto ld = make_inst(module, bb, OP_LOAD, rng.next_range(0, 63), TY_I64, line_base + 5);
        add_def_use(ld, x2);
        return ld;
    }
    return x2;
}

std::shared_ptr<IrFunc> build_structured_func(
    const std::shared_ptr<IrModule>& module,
    Rng& rng,
    int64_t func_idx,
    int64_t num_motifs,
    int64_t epoch) {
    int64_t fid = module->next_func_id++;
    bool is_hot = (func_idx % 4) == 0;
    int64_t name_hash = mix_hash(fid * 97 + epoch * 13, 4099 + func_idx);
    auto func = std::make_shared<IrFunc>(fid, name_hash, epoch, is_hot);
    func->module_ref = module;

    int64_t line = 10 + (func_idx % 50) * 10;
    auto entry = make_block(module, func, BB_ENTRY, line);
    func->entry = entry;

    auto p0 = make_inst(module, entry, OP_PARAM, 0, TY_I64, line + 1);
    auto p1 = make_inst(module, entry, OP_PARAM, 1, TY_I64, line + 2);
    auto c0 = make_inst(module, entry, OP_CONST, 0, TY_I64, line + 3);
    auto c1 = make_inst(module, entry, OP_CONST, 1, TY_I64, line + 4);
    auto c_inv = make_inst(module, entry, OP_CONST, rng.next_range(3, 29), TY_I64, line + 5);
    auto inv_expr = make_inst(module, entry, OP_MUL, 0, TY_I64, line + 6);
    add_def_use(inv_expr, p0);
    add_def_use(inv_expr, c_inv);

    int64_t gid = module->next_global_id++;
    auto glob = std::make_shared<IrGlobal>(gid, mix_hash(name_hash, gid), 8 * rng.next_range(1, 16), (gid & 1) == 0);
    glob->owner_func = func;
    glob->init_inst = c_inv;
    module->globals.push_back(glob);

    auto cur_bb = entry;
    auto cur_val = emit_block_compute(module, entry, p0, p1, c0, c1, rng, line + 7, true);

    for (int64_t m = 0; m < num_motifs; ++m) {
        int64_t mb = line + (m + 1) * 20;
        int64_t motif = (func_idx + m) % 4;

        if (motif == 0) {
            auto cond = make_inst(module, cur_bb, OP_CMP, 0, TY_BOOL, mb);
            add_def_use(cond, cur_val);
            add_def_use(cond, p1);

            auto then_bb = make_block(module, func, 0, mb + 2);
            auto else_bb = make_block(module, func, 0, mb + 5);
            auto merge_bb = make_block(module, func, 0, mb + 8);
            emit_br_cond(module, cur_bb, cond, then_bb, else_bb, mb + 1);

            auto vt = emit_block_compute(module, then_bb, cur_val, p0, c0, c1, rng, mb + 3, true);
            auto ve = emit_block_compute(module, else_bb, cur_val, p1, c0, c1, rng, mb + 6, true);

            if ((m & 1) == 0) {
                auto tramp = make_block(module, func, BB_COLD, mb + 7);
                emit_jmp(module, then_bb, tramp, mb + 7);
                emit_jmp(module, tramp, merge_bb, mb + 7);
                merge_bb->phi_inputs.push_back(tramp);
            } else {
                emit_jmp(module, then_bb, merge_bb, mb + 7);
                merge_bb->phi_inputs.push_back(then_bb);
            }
            emit_jmp(module, else_bb, merge_bb, mb + 7);
            merge_bb->phi_inputs.push_back(else_bb);

            auto phi = make_inst(module, merge_bb, OP_PHI, 0, TY_I64, mb + 8);
            add_def_use(phi, vt);
            add_def_use(phi, ve);
            cur_val = emit_block_compute(module, merge_bb, phi, inv_expr, c0, c1, rng, mb + 9, true);
            cur_bb = merge_bb;
        } else if (motif == 1) {
            auto pre_bb = make_block(module, func, 0, mb);
            auto hdr_bb = make_block(module, func, BB_HEADER, mb + 2);
            auto body_bb = make_block(module, func, 0, mb + 5);
            auto latch_bb = make_block(module, func, BB_LATCH, mb + 8);
            auto after_bb = make_block(module, func, 0, mb + 11);

            emit_jmp(module, cur_bb, pre_bb, mb);
            emit_jmp(module, pre_bb, hdr_bb, mb + 1);
            hdr_bb->phi_inputs.push_back(pre_bb);
            hdr_bb->phi_inputs.push_back(latch_bb);

            auto phi = make_inst(module, hdr_bb, OP_PHI, 0, TY_I64, mb + 2);
            add_def_use(phi, cur_val);
            auto cmp = make_inst(module, hdr_bb, OP_CMP, 0, TY_BOOL, mb + 3);
            add_def_use(cmp, phi);
            add_def_use(cmp, c_inv);
            emit_br_cond(module, hdr_bb, cmp, body_bb, after_bb, mb + 4);

            auto licm_cand = make_inst(module, body_bb, OP_ADD, 0, TY_I64, mb + 5);
            add_def_use(licm_cand, p0);
            add_def_use(licm_cand, c_inv);
            auto bv = emit_block_compute(module, body_bb, phi, licm_cand, c0, c1, rng, mb + 6, true);
            emit_jmp(module, body_bb, latch_bb, mb + 7);

            auto lv = make_inst(module, latch_bb, OP_ADD, 0, TY_I64, mb + 8);
            add_def_use(lv, bv);
            add_def_use(lv, c1);
            add_def_use(phi, lv);
            emit_jmp(module, latch_bb, hdr_bb, mb + 9);

            cur_val = make_inst(module, after_bb, OP_SUB, 0, TY_I64, mb + 11);
            add_def_use(cur_val, phi);
            add_def_use(cur_val, c1);
            cur_bb = after_bb;
        } else if (motif == 2) {
            auto outer_hdr = make_block(module, func, BB_HEADER, mb);
            auto inner_hdr = make_block(module, func, BB_HEADER, mb + 3);
            auto inner_body = make_block(module, func, 0, mb + 6);
            auto outer_latch = make_block(module, func, BB_LATCH, mb + 9);
            auto exit_bb = make_block(module, func, 0, mb + 12);

            emit_jmp(module, cur_bb, outer_hdr, mb);
            outer_hdr->phi_inputs.push_back(cur_bb);
            outer_hdr->phi_inputs.push_back(outer_latch);

            auto op_phi = make_inst(module, outer_hdr, OP_PHI, 0, TY_I64, mb + 1);
            add_def_use(op_phi, cur_val);
            auto ocmp = make_inst(module, outer_hdr, OP_CMP, 0, TY_BOOL, mb + 2);
            add_def_use(ocmp, op_phi);
            add_def_use(ocmp, p1);
            emit_br_cond(module, outer_hdr, ocmp, inner_hdr, exit_bb, mb + 2);

            auto ip_phi = make_inst(module, inner_hdr, OP_PHI, 0, TY_I64, mb + 3);
            add_def_use(ip_phi, op_phi);
            auto icmp = make_inst(module, inner_hdr, OP_CMP, 0, TY_BOOL, mb + 4);
            add_def_use(icmp, ip_phi);
            add_def_use(icmp, c_inv);
            emit_br_cond(module, inner_hdr, icmp, inner_body, outer_latch, mb + 5);

            auto inv_in = make_inst(module, inner_body, OP_SHL, 0, TY_I64, mb + 6);
            add_def_use(inv_in, p1);
            add_def_use(inv_in, c1);
            auto iv = emit_block_compute(module, inner_body, ip_phi, inv_in, c0, c1, rng, mb + 7, false);
            add_def_use(ip_phi, iv);
            emit_jmp(module, inner_body, inner_hdr, mb + 8);

            auto ov = make_inst(module, outer_latch, OP_ADD, 0, TY_I64, mb + 9);
            add_def_use(ov, op_phi);
            add_def_use(ov, ip_phi);
            add_def_use(op_phi, ov);
            emit_jmp(module, outer_latch, outer_hdr, mb + 10);

            cur_val = make_inst(module, exit_bb, OP_AND, 0, TY_I64, mb + 12);
            add_def_use(cur_val, op_phi);
            add_def_use(cur_val, p0);
            cur_bb = exit_bb;
        } else {
            auto h1 = make_block(module, func, BB_IRRED, mb + 1);
            auto h2 = make_block(module, func, BB_IRRED, mb + 4);
            auto join = make_block(module, func, 0, mb + 8);
            auto cnd = make_inst(module, cur_bb, OP_CMP, 0, TY_BOOL, mb);
            add_def_use(cnd, cur_val);
            add_def_use(cnd, c0);
            emit_br_cond(module, cur_bb, cnd, h1, h2, mb);

            auto v1 = emit_block_compute(module, h1, cur_val, p0, c0, c1, rng, mb + 2, true);
            auto v2 = emit_block_compute(module, h2, cur_val, p1, c0, c1, rng, mb + 5, true);
            auto c1b = make_inst(module, h1, OP_CMP, 0, TY_BOOL, mb + 3);
            add_def_use(c1b, v1);
            add_def_use(c1b, c1);
            auto c2b = make_inst(module, h2, OP_CMP, 0, TY_BOOL, mb + 6);
            add_def_use(c2b, v2);
            add_def_use(c2b, c1);
            emit_br_cond(module, h1, c1b, h2, join, mb + 3);
            emit_br_cond(module, h2, c2b, h1, join, mb + 6);

            auto jphi = make_inst(module, join, OP_PHI, 0, TY_I64, mb + 8);
            add_def_use(jphi, v1);
            add_def_use(jphi, v2);
            join->phi_inputs.push_back(h1);
            join->phi_inputs.push_back(h2);
            cur_val = jphi;
            cur_bb = join;
        }
    }

    auto dead_a = make_block(module, func, BB_DEAD | BB_COLD, line + 200);
    auto dead_b = make_block(module, func, BB_DEAD | BB_COLD, line + 204);
    auto d1 = make_inst(module, dead_a, OP_CONST, 7, TY_I64, line + 201);
    auto d2 = make_inst(module, dead_b, OP_ADD, 0, TY_I64, line + 205);
    add_def_use(d2, d1);
    add_def_use(d2, d1);
    emit_jmp(module, dead_a, dead_b, line + 202);
    emit_jmp(module, dead_b, dead_a, line + 206);

    auto exit_block = make_block(module, func, BB_EXIT, line + 220);
    emit_jmp(module, cur_bb, exit_block, line + 219);
    auto call_inst = make_inst(module, exit_block, OP_CALL, func_idx & 63, TY_I64, line + 221);
    add_def_use(call_inst, cur_val);
    auto store_inst = make_inst(module, exit_block, OP_STORE, 0, TY_I64, line + 222);
    add_def_use(store_inst, call_inst);
    add_def_use(store_inst, p0);
    emit_ret(module, exit_block, call_inst, line + 223);

    auto dead_i = make_inst(module, entry, OP_SUB, 0, TY_I64, line + 9);
    add_def_use(dead_i, p1);
    add_def_use(dead_i, c1);

    module->funcs.push_back(func);
    return func;
}

void wire_call_graph(const std::shared_ptr<IrModule>& module, Rng& rng, int64_t start_idx) {
    int64_t total = static_cast<int64_t>(module->funcs.size());
    if (total < 2) return;
    int64_t idx = (start_idx < 0) ? 0 : start_idx;
    for (int64_t i = idx; i < total; ++i) {
        auto& f = module->funcs[static_cast<size_t>(i)];
        int64_t t1 = (i + 1) % total;
        if (t1 != i) {
            auto& g = module->funcs[static_cast<size_t>(t1)];
            if (!list_has(f->callees, g)) {
                f->callees.push_back(g);
                module->call_edges += 1;
            }
            if (!list_has(g->callers, f)) g->callers.push_back(f);
        }
        if ((i % 3) == 0 && total >= 3) {
            int64_t t2 = (i + total - 1) % total;
            if (t2 != i) {
                auto& g2 = module->funcs[static_cast<size_t>(t2)];
                if (!list_has(f->callees, g2)) {
                    f->callees.push_back(g2);
                    module->call_edges += 1;
                }
                if (!list_has(g2->callers, f)) g2->callers.push_back(f);
            }
        }
        int64_t extra = rng.next_mod(total);
        if (extra != i && rng.chance(50)) {
            auto& ge = module->funcs[static_cast<size_t>(extra)];
            if (!list_has(f->callees, ge)) {
                f->callees.push_back(ge);
                module->call_edges += 1;
            }
            if (!list_has(ge->callers, f)) ge->callers.push_back(f);
        }
    }
}

int64_t count_module_nodes(const std::shared_ptr<IrModule>& module) {
    int64_t n = static_cast<int64_t>(module->funcs.size() + module->globals.size());
    for (const auto& f : module->funcs) {
        n += static_cast<int64_t>(f->blocks.size() + f->loop_trees.size());
        for (const auto& bb : f->blocks) {
            n += static_cast<int64_t>(bb->insts.size());
        }
    }
    return n;
}

int64_t build_funcs_to_target(
    const std::shared_ptr<IrModule>& module,
    int64_t target_nodes,
    Rng& rng,
    int64_t epoch) {
    int64_t start_idx = static_cast<int64_t>(module->funcs.size());
    int64_t cur_nodes = count_module_nodes(module);
    int64_t built = 0;
    while (cur_nodes < target_nodes) {
        int64_t fidx = static_cast<int64_t>(module->funcs.size());
        int64_t motifs = 2 + (fidx % 3);
        auto f = build_structured_func(module, rng, fidx, motifs, epoch);
        int64_t added = 2 + static_cast<int64_t>(f->blocks.size());
        for (const auto& bb : f->blocks) {
            added += static_cast<int64_t>(bb->insts.size());
        }
        cur_nodes += added;
        built += 1;
    }
    wire_call_graph(module, rng, start_idx);
    return built;
}

std::vector<std::shared_ptr<BasicBlock>> compute_rpo_and_reachability(
    const std::shared_ptr<IrFunc>& func,
    bool allow_ptr_writes) {
    int64_t n = static_cast<int64_t>(func->blocks.size());
    std::vector<std::shared_ptr<BasicBlock>> rpo;
    if (n == 0) return rpo;
    reindex_blocks(func);
    std::vector<int64_t> visited(static_cast<size_t>(n), 0);
    for (int64_t i = 0; i < n; ++i) {
        auto& bb = func->blocks[static_cast<size_t>(i)];
        bb->rpo_order = -1;
        bb->visit_stamp = 0;
        if (allow_ptr_writes) {
            bb->dom_children.clear();
            bb->idom.reset();
        }
        bb->idom_idx = -1;
        bb->dom_depth = 0;
    }

    auto entry_bb = func->entry;
    if (!entry_bb) return rpo;
    std::vector<int64_t> stack_bb;
    std::vector<int64_t> stack_it;
    stack_bb.reserve(static_cast<size_t>(n));
    stack_it.reserve(static_cast<size_t>(n));
    stack_bb.push_back(entry_bb->local_idx);
    stack_it.push_back(0);
    std::vector<int64_t> postorder;
    visited[static_cast<size_t>(entry_bb->local_idx)] = 1;

    while (!stack_bb.empty()) {
        int64_t bi = stack_bb.back();
        int64_t it = stack_it.back();
        auto& bb = func->blocks[static_cast<size_t>(bi)];
        if (it < static_cast<int64_t>(bb->succs.size())) {
            stack_it.back() = it + 1;
            auto& succ = bb->succs[static_cast<size_t>(it)];
            int64_t si = succ->local_idx;
            if (si >= 0 && si < n && visited[static_cast<size_t>(si)] == 0) {
                visited[static_cast<size_t>(si)] = 1;
                stack_bb.push_back(si);
                stack_it.push_back(0);
            }
        } else {
            stack_bb.pop_back();
            stack_it.pop_back();
            postorder.push_back(bi);
        }
    }

    int64_t p_len = static_cast<int64_t>(postorder.size());
    rpo.reserve(static_cast<size_t>(p_len));
    for (int64_t k = 0; k < p_len; ++k) {
        int64_t bi = postorder[static_cast<size_t>(p_len - 1 - k)];
        auto& bb = func->blocks[static_cast<size_t>(bi)];
        bb->rpo_order = k;
        bb->visit_stamp = 1;
        if ((bb->flags & BB_DEAD) != 0) bb->flags -= BB_DEAD;
        rpo.push_back(bb);
    }

    for (int64_t i = 0; i < n; ++i) {
        if (visited[static_cast<size_t>(i)] == 0) {
            auto& bb = func->blocks[static_cast<size_t>(i)];
            bb->flags |= BB_DEAD;
        }
    }
    return rpo;
}

int64_t dom_intersect(const std::vector<int64_t>& doms, int64_t b1_in, int64_t b2_in) {
    int64_t f1 = b1_in;
    int64_t f2 = b2_in;
    while (f1 != f2) {
        while (f1 > f2) f1 = doms[static_cast<size_t>(f1)];
        while (f2 > f1) f2 = doms[static_cast<size_t>(f2)];
    }
    return f1;
}

void build_dominator_tree(
    const std::shared_ptr<IrFunc>&,
    const std::vector<std::shared_ptr<BasicBlock>>& rpo,
    StatsBox& stats,
    bool allow_ptr_writes) {
    int64_t m = static_cast<int64_t>(rpo.size());
    if (m == 0) return;
    std::vector<int64_t> doms(static_cast<size_t>(m), -1);
    doms[0] = 0;

    bool changed = true;
    int64_t iters = 0;
    while (changed && iters < 32) {
        changed = false;
        iters += 1;
        for (int64_t r = 1; r < m; ++r) {
            auto& bb = rpo[static_cast<size_t>(r)];
            int64_t new_idom = -1;
            for (const auto& p : bb->preds) {
                int64_t pr = p->rpo_order;
                if (pr >= 0 && pr < m && doms[static_cast<size_t>(pr)] != -1) {
                    if (new_idom == -1) {
                        new_idom = pr;
                    } else {
                        new_idom = dom_intersect(doms, pr, new_idom);
                    }
                }
            }
            if (new_idom != -1 && doms[static_cast<size_t>(r)] != new_idom) {
                doms[static_cast<size_t>(r)] = new_idom;
                changed = true;
            }
        }
    }
    stats.dom_iters += iters;

    if (allow_ptr_writes) {
        for (int64_t r = 0; r < m; ++r) {
            rpo[static_cast<size_t>(r)]->dom_children.clear();
            rpo[static_cast<size_t>(r)]->idom.reset();
        }
    }

    rpo[0]->idom_idx = 0;
    rpo[0]->dom_depth = 0;
    for (int64_t r = 1; r < m; ++r) {
        auto& bb = rpo[static_cast<size_t>(r)];
        int64_t di = doms[static_cast<size_t>(r)];
        if (di >= 0 && di < m) {
            auto& parent = rpo[static_cast<size_t>(di)];
            bb->idom_idx = parent->local_idx;
            bb->dom_depth = parent->dom_depth + 1;
            if (allow_ptr_writes) {
                bb->idom = parent;
                parent->dom_children.push_back(bb);
            }
        }
    }
}

bool dominates_rpo(
    const std::shared_ptr<IrFunc>& func,
    const std::shared_ptr<BasicBlock>& a,
    const std::shared_ptr<BasicBlock>& b) {
    if (a.get() == b.get()) return true;
    if (a->rpo_order < 0 || b->rpo_order < 0) return false;
    auto cur = b;
    int64_t steps = 0;
    int64_t limit = static_cast<int64_t>(func->blocks.size()) + 2;
    while (steps < limit) {
        int64_t pid = cur->idom_idx;
        if (pid < 0 || pid >= static_cast<int64_t>(func->blocks.size())) return false;
        auto parent = func->blocks[static_cast<size_t>(pid)];
        if (parent.get() == a.get()) return true;
        if (parent.get() == cur.get()) return false;
        cur = parent;
        steps += 1;
    }
    return false;
}

void detect_loop_nests(
    const std::shared_ptr<IrFunc>& func,
    const std::shared_ptr<IrModule>& module,
    const std::vector<std::shared_ptr<BasicBlock>>& rpo,
    StatsBox& stats,
    bool allow_ptr_writes) {
    if (allow_ptr_writes) {
        for (auto& ln : func->loop_trees) {
            ln->header.reset();
            ln->parent_loop.reset();
            ln->children.clear();
            ln->blocks.clear();
            ln->back_edges_from.clear();
        }
        func->loop_trees.clear();
    }
    for (auto& bb : func->blocks) {
        bb->loop_depth = 0;
        bb->freq_weight = 1;
        if (allow_ptr_writes) bb->loop_owner.reset();
    }

    std::vector<int64_t> header_loop(func->blocks.size(), -1);
    std::vector<std::shared_ptr<LoopNode>> found_loops;

    for (const auto& u : rpo) {
        for (const auto& v : u->succs) {
            if (v->rpo_order < 0) continue;
            if (dominates_rpo(func, v, u)) {
                stats.back_edges += 1;
                size_t h_idx = static_cast<size_t>(v->local_idx);
                int64_t lid = header_loop[h_idx];
                std::shared_ptr<LoopNode> ln;
                if (lid == -1) {
                    int64_t nid = module->next_loop_id++;
                    ln = std::make_shared<LoopNode>(nid, 1, 8 + (nid % 16), true);
                    ln->header = v;
                    ln->blocks.push_back(v);
                    header_loop[h_idx] = static_cast<int64_t>(found_loops.size());
                    found_loops.push_back(ln);
                    stats.headers += 1;
                    v->flags |= BB_HEADER;
                } else {
                    ln = found_loops[static_cast<size_t>(lid)];
                }
                if (ln) {
                    ln->back_edges_from.push_back(u);
                    std::vector<std::shared_ptr<BasicBlock>> wl;
                    if (u.get() != v.get() && !list_has(ln->blocks, u)) {
                        ln->blocks.push_back(u);
                        wl.push_back(u);
                    }
                    size_t wi = 0;
                    while (wi < wl.size()) {
                        auto cur = wl[wi++];
                        for (const auto& pred : cur->preds) {
                            if (pred->rpo_order >= 0 && !list_has(ln->blocks, pred)) {
                                ln->blocks.push_back(pred);
                                wl.push_back(pred);
                            }
                        }
                    }
                }
            } else if (v->rpo_order < u->rpo_order) {
                stats.irred_edges += 1;
                v->flags |= BB_IRRED;
            }
        }
    }

    size_t num_loops = found_loops.size();
    for (size_t i = 0; i < num_loops; ++i) {
        auto& li = found_loops[i];
        auto hi = li->header;
        if (!hi) continue;
        std::shared_ptr<LoopNode> best_parent;
        int64_t best_size = INF_POS;
        for (size_t j = 0; j < num_loops; ++j) {
            if (i == j) continue;
            auto& lj = found_loops[j];
            auto hj = lj->header;
            if (hj && list_has(lj->blocks, hi) && lj->blocks.size() >= li->blocks.size()) {
                if (static_cast<int64_t>(lj->blocks.size()) < best_size) {
                    best_size = static_cast<int64_t>(lj->blocks.size());
                    best_parent = lj;
                }
            }
        }
        if (best_parent) {
            li->parent_loop = best_parent;
            best_parent->children.push_back(li);
            li->depth = best_parent->depth + 1;
            stats.nested_loops += 1;
        }
    }

    for (const auto& ln : found_loops) {
        for (const auto& bb : ln->blocks) {
            if (ln->depth > bb->loop_depth) {
                bb->loop_depth = ln->depth;
                int64_t fw = 1;
                for (int64_t d = 0; d < bb->loop_depth; ++d) fw *= 4;
                bb->freq_weight = fw & 1023;
                if (allow_ptr_writes) bb->loop_owner = ln;
            }
        }
    }

    if (allow_ptr_writes) {
        func->loop_trees = std::move(found_loops);
    } else {
        for (auto& ln : found_loops) {
            ln->header.reset();
            ln->parent_loop.reset();
            ln->children.clear();
            ln->blocks.clear();
            ln->back_edges_from.clear();
        }
    }
}

int64_t eval_const_binop(int64_t op, int64_t a, int64_t b) {
    if (op == OP_ADD) return (a + b) & MASK30;
    if (op == OP_SUB) return (a - b) & MASK30;
    if (op == OP_MUL) return (a * b) & MASK30;
    if (op == OP_AND) return a & b;
    if (op == OP_XOR) return bit_xor(a, b);
    if (op == OP_SHL) return (a << (b & 15)) & MASK30;
    return 0;
}

void pass_const_fold(const std::shared_ptr<IrFunc>& func, int64_t rho_pct, Rng& rng, StatsBox& stats) {
    for (const auto& bb : func->blocks) {
        if ((bb->flags & BB_DEAD) != 0) continue;
        for (const auto& inst : bb->insts) {
            if ((inst->flags & INST_DEAD) != 0 || inst->operands.size() != 2) continue;
            int64_t op = inst->opcode;
            if (op < OP_ADD || op > OP_XOR) continue;
            auto a = inst->operands[0];
            auto b = inst->operands[1];
            if (a->opcode == OP_CONST && b->opcode == OP_CONST) {
                int64_t folded_val = eval_const_binop(op, a->const_val, b->const_val);
                stats.folded += 1;
                if (rng.chance(rho_pct)) {
                    unlink_operand_edges(inst);
                    inst->opcode = OP_CONST;
                    inst->const_val = folded_val;
                    inst->flags = INST_PURE;
                    stats.cfg_rewires += 1;
                }
            } else if (op == OP_ADD && b->opcode == OP_CONST && b->const_val == 0) {
                stats.folded += 1;
                if (rng.chance(rho_pct)) {
                    stats.cfg_rewires += replace_all_uses(inst, a);
                    unlink_operand_edges(inst);
                    inst->flags |= INST_DEAD;
                }
            } else if (op == OP_MUL && b->opcode == OP_CONST && b->const_val == 1) {
                stats.folded += 1;
                if (rng.chance(rho_pct)) {
                    stats.cfg_rewires += replace_all_uses(inst, a);
                    unlink_operand_edges(inst);
                    inst->flags |= INST_DEAD;
                }
            } else if (op == OP_XOR && a.get() == b.get()) {
                stats.folded += 1;
                if (rng.chance(rho_pct)) {
                    unlink_operand_edges(inst);
                    inst->opcode = OP_CONST;
                    inst->const_val = 0;
                    inst->flags = INST_PURE;
                    stats.cfg_rewires += 1;
                }
            }
        }
    }
}

int64_t gvn_hash_key(int64_t op, int64_t v1, int64_t v2, int64_t cval, int64_t table_mask) {
    int64_t h = mix_hash(op * 37 + 11, v1);
    h = mix_hash(h, v2);
    h = mix_hash(h, cval);
    return h & table_mask;
}

void pass_gvn(
    const std::shared_ptr<IrFunc>& func,
    const std::vector<std::shared_ptr<BasicBlock>>& rpo,
    int64_t rho_pct,
    Rng& rng,
    StatsBox& stats) {
    if (rpo.empty()) return;
    constexpr int64_t table_cap = 128;
    constexpr int64_t table_mask = table_cap - 1;
    std::vector<int64_t> ht_occ(table_cap, 0);
    std::vector<int64_t> ht_op(table_cap, 0);
    std::vector<int64_t> ht_v1(table_cap, 0);
    std::vector<int64_t> ht_v2(table_cap, 0);
    std::vector<int64_t> ht_c(table_cap, 0);
    std::vector<int64_t> ht_blk(table_cap, 0);
    std::vector<int64_t> ht_ins(table_cap, 0);

    int64_t next_vn = 1;
    for (const auto& bb : rpo) {
        int64_t bi = bb->local_idx;
        for (size_t ii = 0; ii < bb->insts.size(); ++ii) {
            auto& inst = bb->insts[ii];
            if ((inst->flags & INST_DEAD) != 0) continue;
            if ((inst->flags & INST_PURE) == 0) {
                inst->value_num = next_vn++;
                continue;
            }
            int64_t op = inst->opcode;
            int64_t v1 = 0;
            int64_t v2 = 0;
            int64_t cval = inst->const_val;
            if (inst->operands.size() >= 1) v1 = inst->operands[0]->value_num;
            if (inst->operands.size() >= 2) v2 = inst->operands[1]->value_num;
            if ((inst->flags & INST_COMM) != 0 && v1 > v2) {
                int64_t tmp = v1;
                v1 = v2;
                v2 = tmp;
            }

            int64_t slot = gvn_hash_key(op, v1, v2, cval, table_mask);
            int64_t probes = 0;
            bool found = false;
            while (probes < table_cap) {
                size_t uslot = static_cast<size_t>(slot);
                if (ht_occ[uslot] == 0) break;
                if (ht_op[uslot] == op && ht_v1[uslot] == v1 && ht_v2[uslot] == v2 && ht_c[uslot] == cval) {
                    auto& def_blk = func->blocks[static_cast<size_t>(ht_blk[uslot])];
                    if (dominates_rpo(func, def_blk, bb)) {
                        auto& def_inst = def_blk->insts[static_cast<size_t>(ht_ins[uslot])];
                        inst->value_num = def_inst->value_num;
                        stats.gvn_dedup += 1;
                        if (def_inst.get() != inst.get() && rng.chance(rho_pct)) {
                            stats.cfg_rewires += replace_all_uses(inst, def_inst);
                            unlink_operand_edges(inst);
                            inst->flags |= INST_DEAD;
                        } else {
                            stats.gvn_hits_dry += 1;
                        }
                        found = true;
                        break;
                    }
                }
                slot = (slot + 1) & table_mask;
                probes += 1;
            }

            if (!found) {
                inst->value_num = next_vn++;
                size_t uslot = static_cast<size_t>(slot);
                if (probes < table_cap && ht_occ[uslot] == 0) {
                    ht_occ[uslot] = 1;
                    ht_op[uslot] = op;
                    ht_v1[uslot] = v1;
                    ht_v2[uslot] = v2;
                    ht_c[uslot] = cval;
                    ht_blk[uslot] = bi;
                    ht_ins[uslot] = static_cast<int64_t>(ii);
                }
            }
        }
    }
}

void pass_jump_thread_and_split(
    const std::shared_ptr<IrFunc>& func,
    const std::shared_ptr<IrModule>& module,
    int64_t rho_pct,
    Rng& rng,
    StatsBox& stats) {
    size_t orig_len = func->blocks.size();

    for (size_t bi = 0; bi < orig_len; ++bi) {
        auto t = func->blocks[bi];
        if ((t->flags & BB_DEAD) != 0 || (t->flags & BB_ENTRY) != 0) continue;
        if (t->insts.size() != 1 || t->succs.size() != 1 || t->preds.empty()) continue;
        auto term = get_terminator(t);
        if (!term || term->opcode != OP_JMP) continue;
        auto dest = t->succs[0];
        if (dest.get() == t.get() || dest.get() == func->entry.get()) continue;
        if (rng.chance(rho_pct)) {
            auto preds_snap = t->preds;
            bool moved = false;
            for (const auto& p : preds_snap) {
                if (p.get() == t.get() || p.get() == dest.get()) continue;
                auto pt = get_terminator(p);
                if (pt) {
                    if (pt->target_block.get() == t.get()) pt->target_block = dest;
                    if (pt->alt_block.get() == t.get()) pt->alt_block = dest;
                }
                disconnect_cfg(p, t);
                connect_cfg(p, dest);
                list_replace_bb(dest->phi_inputs, t, p);
                moved = true;
                stats.cfg_rewires += 1;
            }
            if (moved) {
                stats.jump_threaded += 1;
                if (t->preds.empty()) t->flags |= BB_DEAD;
            }
        }
    }

    int64_t split_budget = 2;
    int64_t splits_done = 0;
    for (size_t bi = 0; bi < orig_len; ++bi) {
        if (splits_done >= split_budget) break;
        auto src = func->blocks[bi];
        if ((src->flags & BB_DEAD) != 0 || src->succs.size() <= 1) continue;
        auto succs_snap = src->succs;
        for (const auto& dst : succs_snap) {
            if (splits_done >= split_budget) break;
            if ((dst->flags & BB_DEAD) != 0 || dst->preds.size() <= 1) continue;
            if (rng.chance(rho_pct)) {
                auto split_bb = make_block(module, func, BB_SPLIT, src->span.line + 1);
                auto sterm = get_terminator(src);
                if (sterm) {
                    if (sterm->target_block.get() == dst.get()) {
                        sterm->target_block = split_bb;
                    } else if (sterm->alt_block.get() == dst.get()) {
                        sterm->alt_block = split_bb;
                    }
                }
                disconnect_cfg(src, dst);
                connect_cfg(src, split_bb);
                emit_jmp(module, split_bb, dst, src->span.line + 2);
                list_replace_bb(dst->phi_inputs, src, split_bb);
                stats.blocks_split += 1;
                stats.cfg_rewires += 2;
                splits_done += 1;
            }
        }
    }
}

std::shared_ptr<BasicBlock> find_preheader(const std::shared_ptr<LoopNode>& ln) {
    auto hdr = ln->header;
    if (!hdr) return nullptr;
    std::shared_ptr<BasicBlock> candidate;
    int64_t outside_preds = 0;
    for (const auto& p : hdr->preds) {
        if (!list_has(ln->blocks, p)) {
            candidate = p;
            outside_preds += 1;
        }
    }
    return (outside_preds == 1) ? candidate : nullptr;
}

bool is_loop_invariant(const std::shared_ptr<IrInst>& inst, const std::shared_ptr<LoopNode>& ln) {
    if ((inst->flags & INST_PURE) == 0 || (inst->flags & INST_PHI) != 0 || (inst->flags & INST_TERM) != 0) {
        return false;
    }
    if ((inst->flags & INST_DEAD) != 0 || (inst->flags & INST_HOISTED) != 0) return false;
    if (inst->operands.empty()) return false;
    for (const auto& op : inst->operands) {
        if (op->opcode == OP_CONST || op->opcode == OP_PARAM || (op->flags & INST_HOISTED) != 0) {
            continue;
        }
        auto pb = op->parent_block.lock();
        if (!pb) return false;
        if (list_has(ln->blocks, pb)) return false;
    }
    return true;
}

void pass_licm(const std::shared_ptr<IrFunc>& func, int64_t rho_pct, Rng& rng, StatsBox& stats) {
    for (const auto& ln : func->loop_trees) {
        auto pre = find_preheader(ln);
        if (!pre) continue;
        auto pre_term = get_terminator(pre);
        for (const auto& bb : ln->blocks) {
            if (bb.get() == ln->header.get()) continue;
            std::vector<std::shared_ptr<IrInst>> keep_insts;
            keep_insts.reserve(bb->insts.size());
            bool moved_any = false;
            for (const auto& inst : bb->insts) {
                if (is_loop_invariant(inst, ln)) {
                    if (rng.chance(rho_pct)) {
                        inst->flags |= INST_HOISTED;
                        inst->parent_block = pre;
                        if (pre_term && !pre->insts.empty()) {
                            auto last = pre->insts.back();
                            pre->insts.back() = inst;
                            pre->insts.push_back(last);
                        } else {
                            pre->insts.push_back(inst);
                        }
                        pre->cost = pre->cost.add(inst->cost);
                        stats.licm_hoisted += 1;
                        stats.hoisted_insts += 1;
                        stats.cfg_rewires += 1;
                        moved_any = true;
                        continue;
                    } else {
                        stats.licm_hits_dry += 1;
                    }
                }
                keep_insts.push_back(inst);
            }
            if (moved_any) bb->insts = std::move(keep_insts);
        }
    }
}

void pass_dce_and_prune(const std::shared_ptr<IrFunc>& func, int64_t rho_pct, Rng& rng, StatsBox& stats) {
    std::vector<std::shared_ptr<IrInst>> wl;
    for (const auto& bb : func->blocks) {
        for (const auto& inst : bb->insts) {
            bool dead_flag = (inst->flags & INST_DEAD) != 0;
            bool unpinned_unused = (inst->flags & INST_PINNED) == 0 && inst->users.empty();
            if (dead_flag || unpinned_unused) wl.push_back(inst);
        }
    }

    size_t wi = 0;
    while (wi < wl.size()) {
        auto inst = wl[wi++];
        if (rng.chance(rho_pct)) {
            auto ops = inst->operands;
            for (const auto& op : ops) {
                op->users = list_remove(op->users, inst);
                if ((op->flags & INST_PINNED) == 0 && op->users.empty() && (op->flags & INST_DEAD) == 0) {
                    wl.push_back(op);
                }
            }
            inst->operands.clear();
            inst->flags |= INST_DEAD;
            stats.dce_removed += 1;
            stats.cfg_rewires += 1;
        } else {
            stats.dce_hits_dry += 1;
        }
    }

    std::vector<std::shared_ptr<BasicBlock>> live_blocks;
    live_blocks.reserve(func->blocks.size());
    auto entry_bb = func->entry;
    CostMetrics total_cost{0, 0, 0, 0};
    for (const auto& bb : func->blocks) {
        if ((bb->flags & BB_DEAD) != 0 && bb.get() != entry_bb.get()) {
            if (rng.chance(rho_pct)) {
                for (const auto& s : bb->succs) s->preds = list_remove(s->preds, bb);
                for (const auto& p : bb->preds) p->succs = list_remove(p->succs, bb);
                bb->succs.clear();
                bb->preds.clear();
                bb->phi_inputs.clear();
                for (auto& inst : bb->insts) {
                    inst->operands.clear();
                    inst->users.clear();
                    inst->target_block.reset();
                    inst->alt_block.reset();
                    inst->parent_block.reset();
                }
                bb->insts.clear();
                bb->dom_children.clear();
                bb->idom.reset();
                bb->loop_owner.reset();
                bb->parent_func.reset();
                stats.dead_pruned += 1;
                stats.cfg_rewires += 1;
                continue;
            }
        }
        std::vector<std::shared_ptr<IrInst>> live_insts;
        live_insts.reserve(bb->insts.size());
        for (const auto& inst : bb->insts) {
            if ((inst->flags & INST_DEAD) != 0 && (inst->flags & INST_TERM) == 0 && rng.chance(rho_pct)) {
                continue;
            }
            live_insts.push_back(inst);
        }
        if (live_insts.size() != bb->insts.size()) bb->insts = std::move(live_insts);
        total_cost = total_cost.add(bb->cost);
        live_blocks.push_back(bb);
    }
    if (live_blocks.size() != func->blocks.size()) {
        func->blocks = std::move(live_blocks);
        reindex_blocks(func);
    }
    func->summary_cost = total_cost;
}

void verify_func_integrity(const std::shared_ptr<IrFunc>& func) {
    if (!func->entry) giveup("Function missing entry block in ir_opt_engine");
    if (func->blocks.empty()) giveup("Function has zero blocks in ir_opt_engine");
    for (const auto& bb : func->blocks) {
        if (bb->id <= 0) giveup("Corrupt block id in ir_opt_engine");
        if (bb->parent_func.lock().get() != func.get()) {
            giveup("Broken weak parent_func back-pointer in ir_opt_engine");
        }
        for (const auto& s : bb->succs) {
            if (s->id <= 0) giveup("Corrupt successor block in ir_opt_engine");
        }
    }
}

void optimize_func(
    const std::shared_ptr<IrModule>& module,
    const std::shared_ptr<IrFunc>& func,
    int64_t rho_pct,
    Rng& rng,
    StatsBox& stats) {
    bool allow_ptr_writes = rho_pct > 0;
    auto rpo = compute_rpo_and_reachability(func, allow_ptr_writes);
    build_dominator_tree(func, rpo, stats, allow_ptr_writes);
    detect_loop_nests(func, module, rpo, stats, allow_ptr_writes);
    if (rho_pct > 0) {
        pass_const_fold(func, rho_pct, rng, stats);
        pass_gvn(func, rpo, rho_pct, rng, stats);
        pass_jump_thread_and_split(func, module, rho_pct, rng, stats);
        pass_licm(func, rho_pct, rng, stats);
        pass_dce_and_prune(func, rho_pct, rng, stats);
    } else {
        pass_const_fold(func, 0, rng, stats);
        pass_gvn(func, rpo, 0, rng, stats);
        pass_licm(func, 0, rng, stats);
        pass_dce_and_prune(func, 0, rng, stats);
    }
    verify_func_integrity(func);
}

void run_incremental_epoch(
    const std::shared_ptr<IrModule>& module,
    int64_t epoch,
    int64_t target_nodes,
    int64_t rho_pct,
    int64_t survival_pct,
    Rng& rng,
    StatsBox& stats) {
    module->epoch = epoch;
    int64_t old_n = static_cast<int64_t>(module->funcs.size());
    if (old_n == 0) return;
    int64_t keep_count = (old_n * survival_pct) / 100;
    if (keep_count < 0) keep_count = 0;
    if (keep_count > old_n) keep_count = old_n;

    int64_t offset = (epoch * 7) % old_n;
    std::vector<int64_t> is_kept(static_cast<size_t>(old_n), 0);
    std::vector<std::shared_ptr<IrFunc>> kept;
    kept.reserve(static_cast<size_t>(keep_count));
    for (int64_t k = 0; k < keep_count; ++k) {
        int64_t idx = (offset + k) % old_n;
        is_kept[static_cast<size_t>(idx)] = 1;
        kept.push_back(module->funcs[static_cast<size_t>(idx)]);
    }

    std::vector<std::shared_ptr<IrFunc>> evicted;
    for (int64_t i = 0; i < old_n; ++i) {
        if (is_kept[static_cast<size_t>(i)] == 0) {
            auto& ef = module->funcs[static_cast<size_t>(i)];
            stats.blocks_evicted += static_cast<int64_t>(ef->blocks.size());
            evicted.push_back(ef);
        }
    }

    for (const auto& kf : kept) {
        std::vector<std::shared_ptr<IrFunc>> new_callees;
        for (const auto& target : kf->callees) {
            if (!list_has(evicted, target)) new_callees.push_back(target);
        }
        kf->callees = std::move(new_callees);

        std::vector<std::shared_ptr<IrFunc>> new_callers;
        for (const auto& src : kf->callers) {
            if (!list_has(evicted, src)) new_callers.push_back(src);
        }
        kf->callers = std::move(new_callers);
    }

    std::vector<std::shared_ptr<IrGlobal>> kept_globals;
    for (const auto& g : module->globals) {
        auto ow = g->owner_func.lock();
        if (ow && list_has(kept, ow)) kept_globals.push_back(g);
    }
    module->globals = std::move(kept_globals);
    module->funcs = std::move(kept);

    // Explicitly break cycles on unreachable evicted functions for leak-free C++17 baseline.
    for (const auto& ef : evicted) {
        teardown_func(ef);
    }
    evicted.clear();

    int64_t built = build_funcs_to_target(module, target_nodes, rng, epoch);
    stats.funcs_rebuilt += built;

    for (size_t fi = 0; fi < module->funcs.size(); ++fi) {
        auto& f = module->funcs[fi];
        if (f->epoch_born == epoch || (static_cast<int64_t>(fi) % 2) == (epoch & 1)) {
            optimize_func(module, f, rho_pct, rng, stats);
        } else {
            auto rpo = compute_rpo_and_reachability(f, rho_pct > 0);
            build_dominator_tree(f, rpo, stats, rho_pct > 0);
        }
    }
}

int64_t compute_module_checksum(const std::shared_ptr<IrModule>& module, const StatsBox& stats) {
    int64_t h = mix_hash(146959810LL, module->epoch);
    h = mix_hash(h, static_cast<int64_t>(module->funcs.size()));
    h = mix_hash(h, static_cast<int64_t>(module->globals.size()));
    for (const auto& f : module->funcs) {
        h = mix_hash(h, f->id);
        h = mix_hash(h, static_cast<int64_t>(f->blocks.size()));
        h = mix_hash(h, static_cast<int64_t>(f->callees.size()));
        h = mix_hash(h, static_cast<int64_t>(f->loop_trees.size()));
        h = mix_hash(h, f->summary_cost.weighted_cost());
        for (const auto& bb : f->blocks) {
            h = mix_hash(h, bb->id);
            h = mix_hash(h, bb->rpo_order + 1);
            h = mix_hash(h, bb->dom_depth);
            h = mix_hash(h, bb->loop_depth);
            h = mix_hash(h, static_cast<int64_t>(bb->preds.size()));
            h = mix_hash(h, static_cast<int64_t>(bb->succs.size()));
            h = mix_hash(h, static_cast<int64_t>(bb->insts.size()));
            h = mix_hash(h, bb->span.hash_mix());
            for (const auto& inst : bb->insts) {
                h = mix_hash(h, inst->opcode);
                h = mix_hash(h, inst->const_val);
                h = mix_hash(h, inst->value_num);
                h = mix_hash(h, static_cast<int64_t>(inst->operands.size()));
                h = mix_hash(h, static_cast<int64_t>(inst->users.size()));
            }
        }
    }
    h = mix_hash(h, stats.snapshot_loops().checksum());
    h = mix_hash(h, stats.snapshot_passes().checksum());
    return h;
}

int64_t arg_or_default(int argc, char** argv, int idx, int64_t default_val) {
    if (argc > idx) return std::stoll(argv[idx]);
    return default_val;
}

int64_t run_once(
    int64_t target_nodes,
    int64_t rho_pct,
    int64_t survival_pct,
    int64_t epochs,
    bool do_report) {
    int64_t t0 = now_ns();
    Rng rng(20261219LL);
    auto module = std::make_shared<IrModule>(1);
    StatsBox stats;
    (void)build_funcs_to_target(module, target_nodes, rng, 0);
    int64_t t1 = now_ns();

    for (const auto& f : module->funcs) {
        optimize_func(module, f, rho_pct, rng, stats);
    }
    for (int64_t ep = 1; ep <= epochs; ++ep) {
        run_incremental_epoch(module, ep, target_nodes, rho_pct, survival_pct, rng, stats);
    }
    int64_t checksum = compute_module_checksum(module, stats);
    int64_t final_nodes = count_module_nodes(module);
    stats.node_count_est = final_nodes;
    int64_t t2 = now_ns();

    teardown_module(module);
    module.reset();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " "
                  << drop_us << " " << total_us << "\n";
        std::cout << "STATS " << final_nodes << " " << stats.folded << " "
                  << stats.gvn_dedup << " " << stats.jump_threaded << " "
                  << stats.blocks_split << " " << stats.dead_pruned << " "
                  << stats.licm_hoisted << " " << stats.dce_removed << " "
                  << stats.cfg_rewires << " " << stats.blocks_evicted << " "
                  << stats.funcs_rebuilt << "\n";
    }
    return checksum;
}

}  // namespace

int main(int argc, char** argv) {
    int64_t samples = clamp_int(arg_or_default(argc, argv, 1, 3), 1, 50);
    int64_t warmup = clamp_int(arg_or_default(argc, argv, 2, 1), 0, 10);
    int64_t target_nodes = clamp_int(arg_or_default(argc, argv, 3, 10000), 200, 1000000);
    int64_t rho_pct = clamp_int(arg_or_default(argc, argv, 4, 50), 0, 100);
    int64_t survival_pct = clamp_int(arg_or_default(argc, argv, 5, 50), 0, 100);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 6, 4), 1, 20);

    int64_t ref_checksum = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t chk = run_once(target_nodes, rho_pct, survival_pct, epochs, false);
        if (ref_checksum < 0) {
            ref_checksum = chk;
        } else if (chk != ref_checksum) {
            giveup("Non-deterministic checksum during warmup in ir_opt_engine");
        }
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t chk = run_once(target_nodes, rho_pct, survival_pct, epochs, true);
        if (ref_checksum < 0) {
            ref_checksum = chk;
        } else if (chk != ref_checksum) {
            giveup("Non-deterministic checksum during sample in ir_opt_engine");
        }
    }

    std::cout << "CHECKSUM " << ref_checksum << "\n";
    std::cout << "RESULT " << samples << " " << target_nodes << " "
              << rho_pct << " " << survival_pct << " " << epochs << " "
              << ref_checksum << " verified=true\n";
    return 0;
}
