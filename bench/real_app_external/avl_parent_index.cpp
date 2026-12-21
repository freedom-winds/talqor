// Unseen External Benchmark (Phase 7D Stratum 1-A, C++17 Reference): Parent-Pointer AVL Ordered Index
//
// Bit-for-bit parity counterpart to `avl_parent_index.tq`.
// Uses `std::shared_ptr` across all bidirectional links (`left`, `right`,
// `parent`) with explicit link clearing on deletion and iterative cycle
// breaking on teardown so zero memory leaks occur.
//
// External provenance:
//   - G. M. Adelson-Velsky and E. M. Landis, "An Algorithm for the Organization
//     of Information," Doklady Akademii Nauk SSSR, 146(2):263-266, 1962
//     (English translation: Soviet Mathematics Doklady, 3:1259-1263, 1962).

#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <memory>
#include <string>
#include <vector>

namespace {

constexpr int64_t MASK30 = 1073741823LL;
constexpr int64_t PM_IA = 16807LL;
constexpr int64_t PM_IM = 2147483647LL;
constexpr int64_t PM_IQ = 127773LL;
constexpr int64_t PM_IR = 2836LL;

int64_t now_ns() {
    auto now = std::chrono::steady_clock::now().time_since_epoch();
    return std::chrono::duration_cast<std::chrono::nanoseconds>(now).count();
}

void giveup(const char* msg) {
    std::cerr << msg << "\n";
    std::exit(1);
}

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

int64_t max_int(int64_t a, int64_t b) {
    return (a > b) ? a : b;
}

struct LehmerRng {
    int64_t seed;

    explicit LehmerRng(int64_t s_in) {
        int64_t s = s_in % PM_IM;
        if (s <= 0) s = 123456789LL;
        seed = s;
    }

    int64_t next_int() {
        int64_t k = seed / PM_IQ;
        int64_t s = PM_IA * (seed - k * PM_IQ) - PM_IR * k;
        if (s < 0) s += PM_IM;
        seed = s;
        return s;
    }

    int64_t next_mod(int64_t m) {
        if (m <= 1) return 0;
        return next_int() % m;
    }
};

struct AvlNode {
    int64_t key;
    int64_t val;
    int64_t height = 1;
    std::shared_ptr<AvlNode> left;
    std::shared_ptr<AvlNode> right;
    std::shared_ptr<AvlNode> parent;

    AvlNode(int64_t k, int64_t v) : key(k), val(v) {}
};

struct AvlStats {
    int64_t inserts = 0;
    int64_t updates = 0;
    int64_t deletes = 0;
    int64_t range_ops = 0;
    int64_t lookups = 0;
    int64_t hits = 0;
    int64_t rot_left = 0;
    int64_t rot_right = 0;
    int64_t rebalance_steps = 0;
    int64_t val_sum = 0;
};

inline std::shared_ptr<AvlNode> req_node(const std::shared_ptr<AvlNode>& n) {
    if (!n) giveup("Unexpected null AvlNode pointer in avl_parent_index");
    return n;
}

inline int64_t node_height(const std::shared_ptr<AvlNode>& n) {
    if (!n) return 0;
    return n->height;
}

inline void refresh_height(const std::shared_ptr<AvlNode>& n) {
    n->height = 1 + max_int(node_height(n->left), node_height(n->right));
}

inline int64_t balance_factor(const std::shared_ptr<AvlNode>& n) {
    return node_height(n->left) - node_height(n->right);
}

struct AvlTree {
    std::shared_ptr<AvlNode> root;
    int64_t size = 0;
    AvlStats& stats;

    explicit AvlTree(AvlStats& st) : stats(st) {}

    void replace_child_link(
        const std::shared_ptr<AvlNode>& p,
        const std::shared_ptr<AvlNode>& old_child,
        const std::shared_ptr<AvlNode>& new_child
    ) {
        if (!p) {
            root = new_child;
        } else {
            if (p->left == old_child) p->left = new_child;
            else p->right = new_child;
        }
        if (new_child) new_child->parent = p;
    }

    std::shared_ptr<AvlNode> rotate_left(const std::shared_ptr<AvlNode>& x) {
        auto y = req_node(x->right);
        auto b = y->left;
        auto p = x->parent;

        y->left = x;
        x->right = b;
        if (b) b->parent = x;
        x->parent = y;
        replace_child_link(p, x, y);

        refresh_height(x);
        refresh_height(y);
        stats.rot_left++;
        return y;
    }

    std::shared_ptr<AvlNode> rotate_right(const std::shared_ptr<AvlNode>& y) {
        auto x = req_node(y->left);
        auto b = x->right;
        auto p = y->parent;

        x->right = y;
        y->left = b;
        if (b) b->parent = y;
        y->parent = x;
        replace_child_link(p, y, x);

        refresh_height(y);
        refresh_height(x);
        stats.rot_right++;
        return x;
    }

    void rebalance_up(const std::shared_ptr<AvlNode>& start) {
        auto cur = start;
        while (cur) {
            stats.rebalance_steps++;
            int64_t old_h = cur->height;
            refresh_height(cur);
            int64_t bf = balance_factor(cur);
            auto next_up = cur->parent;

            if (bf > 1) {
                auto lc = req_node(cur->left);
                if (balance_factor(lc) < 0) rotate_left(lc);
                auto nr = rotate_right(cur);
                next_up = nr->parent;
            } else if (bf < -1) {
                auto rc = req_node(cur->right);
                if (balance_factor(rc) > 0) rotate_right(rc);
                auto nr = rotate_left(cur);
                next_up = nr->parent;
            } else if (cur->height == old_h) {
                return;
            }
            cur = next_up;
        }
    }

    void insert(int64_t key, int64_t val) {
        if (!root) {
            root = std::make_shared<AvlNode>(key, val);
            size = 1;
            stats.inserts++;
            return;
        }

        auto cur = root;
        std::shared_ptr<AvlNode> parent;
        while (cur) {
            parent = cur;
            if (key == cur->key) {
                cur->val = val;
                stats.updates++;
                return;
            }
            if (key < cur->key) cur = cur->left;
            else cur = cur->right;
        }

        auto pn = req_node(parent);
        auto n = std::make_shared<AvlNode>(key, val);
        n->parent = pn;
        if (key < pn->key) pn->left = n;
        else pn->right = n;
        size++;
        stats.inserts++;
        rebalance_up(pn);
    }

    int64_t find(int64_t key) {
        stats.lookups++;
        auto cur = root;
        while (cur) {
            if (key == cur->key) {
                stats.hits++;
                stats.val_sum = (stats.val_sum + cur->val) & MASK30;
                return cur->val;
            }
            if (key < cur->key) cur = cur->left;
            else cur = cur->right;
        }
        return -1;
    }

    std::shared_ptr<AvlNode> lower_bound(int64_t lo) const {
        auto cur = root;
        std::shared_ptr<AvlNode> cand;
        while (cur) {
            if (cur->key >= lo) {
                cand = cur;
                cur = cur->left;
            } else {
                cur = cur->right;
            }
        }
        return cand;
    }

    static std::shared_ptr<AvlNode> next_node(const std::shared_ptr<AvlNode>& n) {
        if (n->right) {
            auto cur = req_node(n->right);
            while (cur->left) cur = req_node(cur->left);
            return cur;
        }
        auto child = n;
        auto p = n->parent;
        while (p) {
            if (p->left == child) return p;
            child = p;
            p = p->parent;
        }
        return nullptr;
    }

    std::shared_ptr<AvlNode> find_node_exact(int64_t key) const {
        auto cur = root;
        while (cur) {
            if (key == cur->key) return cur;
            if (key < cur->key) cur = cur->left;
            else cur = cur->right;
        }
        return nullptr;
    }

    void delete_node(const std::shared_ptr<AvlNode>& target) {
        auto victim = target;
        if (victim->left && victim->right) {
            auto succ = req_node(victim->right);
            while (succ->left) succ = req_node(succ->left);
            victim->key = succ->key;
            victim->val = succ->val;
            victim = succ;
        }

        auto child = victim->left ? victim->left : victim->right;
        auto p = victim->parent;
        replace_child_link(p, victim, child);
        victim->left.reset();
        victim->right.reset();
        victim->parent.reset();
        size--;
        stats.deletes++;
        rebalance_up(p);
    }

    int64_t delete_range(int64_t lo, int64_t hi) {
        stats.range_ops++;
        std::vector<int64_t> victim_keys;
        auto cur = lower_bound(lo);
        while (cur) {
            if (cur->key > hi) break;
            victim_keys.push_back(cur->key);
            cur = next_node(cur);
        }
        int64_t removed = 0;
        for (int64_t k : victim_keys) {
            auto found = find_node_exact(k);
            if (found) {
                delete_node(found);
                removed++;
            }
        }
        return removed;
    }

    void teardown() {
        if (!root) {
            size = 0;
            return;
        }
        std::vector<std::shared_ptr<AvlNode>> stack;
        stack.push_back(root);
        root.reset();
        while (!stack.empty()) {
            auto n = std::move(stack.back());
            stack.pop_back();
            if (n->left) stack.push_back(n->left);
            if (n->right) stack.push_back(n->right);
            n->left.reset();
            n->right.reset();
            n->parent.reset();
        }
        size = 0;
    }
};

int64_t verify_avl_fast(const AvlTree& tree) {
    if (tree.root && tree.root->parent) {
        giveup("AVL root has non-null parent in avl_parent_index");
    }
    std::vector<std::shared_ptr<AvlNode>> stack;
    size_t sp = 0;
    auto cur = tree.root;
    int64_t prev_key = -1;
    bool have_prev = false;
    int64_t count = 0;
    int64_t h = 37;

    while (cur || sp > 0) {
        while (cur) {
            if (sp < stack.size()) stack[sp] = cur;
            else stack.push_back(cur);
            sp++;
            if (cur->left && cur->left->parent != cur) {
                giveup("Left child parent symmetry violated in avl_parent_index");
            }
            if (cur->right && cur->right->parent != cur) {
                giveup("Right child parent symmetry violated in avl_parent_index");
            }
            int64_t hl = node_height(cur->left);
            int64_t hr = node_height(cur->right);
            int64_t bf = hl - hr;
            if (bf < -1 || bf > 1) {
                giveup("AVL balance factor violated in avl_parent_index");
            }
            if (cur->height != 1 + max_int(hl, hr)) {
                giveup("AVL stored height mismatch in avl_parent_index");
            }
            cur = cur->left;
        }
        sp--;
        auto node = stack[sp];
        if (have_prev && node->key <= prev_key) {
            giveup("AVL BST strict ordering violated in avl_parent_index");
        }
        prev_key = node->key;
        have_prev = true;
        count++;
        h = mix_hash(h, node->key);
        h = mix_hash(h, node->val);
        cur = node->right;
    }

    if (count != tree.size) {
        giveup("AVL count != size in avl_parent_index");
    }
    return h;
}

int64_t run_once(
    int64_t init_keys,
    int64_t epochs,
    int64_t batch_inserts,
    int64_t range_width,
    int64_t lookups_per_epoch,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    AvlStats stats;
    AvlTree tree(stats);
    int64_t key_span = init_keys * 4;
    if (key_span < 32) key_span = 32;

    int64_t seq_cursor = 1;
    for (int64_t i = 0; i < init_keys; ++i) {
        int64_t k = 0;
        if ((i % 5) == 0) {
            k = rng.next_mod(key_span);
        } else {
            k = seq_cursor;
            seq_cursor += 3;
            if (seq_cursor >= key_span) seq_cursor = (seq_cursor % key_span) + 1;
        }
        tree.insert(k, (k * 31 + i + 7) & MASK30);
    }
    int64_t t1 = now_ns();

    int64_t chk = 53;
    int64_t del_cursor = 0;
    int64_t ins_cursor = init_keys * 3;

    for (int64_t ep = 0; ep < epochs; ++ep) {
        for (int64_t j = 0; j < batch_inserts; ++j) {
            int64_t k = 0;
            if ((j % 4) == 0) k = rng.next_mod(key_span);
            else k = (ins_cursor + j * 2) % key_span;
            tree.insert(k, (k * 97 + ep * 13 + j + 3) & MASK30);
        }
        ins_cursor = (ins_cursor + batch_inserts * 3 + 17) % key_span;

        int64_t lo = del_cursor;
        int64_t hi = lo + range_width;
        if (hi >= key_span) hi = key_span - 1;
        int64_t removed = tree.delete_range(lo, hi);
        del_cursor = (del_cursor + range_width + 19) % key_span;
        chk = mix_hash(chk, removed);
        chk = mix_hash(chk, tree.size);

        for (int64_t q = 0; q < lookups_per_epoch; ++q) {
            int64_t qk = rng.next_mod(key_span);
            int64_t v = tree.find(qk);
            if (v >= 0) chk = mix_hash(chk, v);
        }
    }

    int64_t tree_hash = verify_avl_fast(tree);
    chk = mix_hash(chk, tree_hash);
    chk = mix_hash(chk, tree.size);
    chk = mix_hash(chk, stats.inserts);
    chk = mix_hash(chk, stats.updates);
    chk = mix_hash(chk, stats.deletes);
    chk = mix_hash(chk, stats.rot_left);
    chk = mix_hash(chk, stats.rot_right);
    chk = mix_hash(chk, stats.rebalance_steps);
    chk = mix_hash(chk, stats.hits);
    chk = mix_hash(chk, stats.val_sum);
    int64_t t2 = now_ns();

    int64_t final_size = tree.size;
    int64_t final_height = node_height(tree.root);
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    tree.teardown();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << final_size << " "
                  << final_height << " "
                  << stats.inserts << " "
                  << stats.updates << " "
                  << stats.deletes << " "
                  << stats.rot_left << " "
                  << stats.rot_right << " "
                  << stats.rebalance_steps << " "
                  << stats.lookups << " "
                  << stats.hits << " "
                  << stats.val_sum << "\n";
    }
    return chk;
}

int64_t arg_or_default(int argc, char** argv, int idx, int64_t default_val) {
    if (argc > idx) return std::stoll(argv[idx]);
    return default_val;
}

}  // namespace

int main(int argc, char** argv) {
    int64_t samples = clamp_int(arg_or_default(argc, argv, 1, 3), 1, 50);
    int64_t warmup = clamp_int(arg_or_default(argc, argv, 2, 1), 0, 10);
    int64_t init_keys = clamp_int(arg_or_default(argc, argv, 3, 4096), 4, 200000);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 4, 16), 1, 200);
    int64_t batch_inserts = clamp_int(arg_or_default(argc, argv, 5, 512), 1, 50000);
    int64_t range_width = clamp_int(arg_or_default(argc, argv, 6, 1024), 1, 200000);
    int64_t lookups_per_epoch = clamp_int(arg_or_default(argc, argv, 7, 256), 0, 500000);
    int64_t seed = arg_or_default(argc, argv, 8, 19620101);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(init_keys, epochs, batch_inserts, range_width, lookups_per_epoch, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in avl_parent_index");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(init_keys, epochs, batch_inserts, range_width, lookups_per_epoch, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in avl_parent_index");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << init_keys << " " << epochs << " "
              << batch_inserts << " " << range_width << " " << lookups_per_epoch << " "
              << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
