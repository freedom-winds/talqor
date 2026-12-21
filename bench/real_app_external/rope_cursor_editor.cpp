// Unseen External Benchmark (Phase 7D Stratum 1-B, C++17 Reference): Parent-Linked Text Rope & Cursor Editor
//
// Bit-for-bit parity counterpart to `rope_cursor_editor.tq`.
// Uses `std::shared_ptr` across all bidirectional links (`left`, `right`,
// `parent`) and transient `RopeCursor` handles, with explicit link clearing
// on split/concat and iterative cycle breaking on teardown so zero memory
// leaks occur.
//
// External provenance:
//   - Hans-J. Boehm, Russ Atkinson, and Michael Plass, "Ropes: An Alternative
//     to Strings," Software-Practice and Experience, 25(12):1315-1330, Dec 1995.
//     DOI: 10.1002/spe.4380251203.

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

struct RopeNode {
    bool is_leaf;
    int64_t weight = 0;
    int64_t total_len = 0;
    int64_t height = 1;
    std::vector<int64_t> data;
    std::shared_ptr<RopeNode> left;
    std::shared_ptr<RopeNode> right;
    std::shared_ptr<RopeNode> parent;

    RopeNode(bool leaf_flag, std::vector<int64_t> d) : is_leaf(leaf_flag), data(std::move(d)) {
        if (is_leaf) {
            int64_t n = static_cast<int64_t>(data.size());
            weight = n;
            total_len = n;
        }
    }
};

struct RopeCursor {
    std::shared_ptr<RopeNode> leaf;
    int64_t offset;
    int64_t doc_pos;
    int64_t version;

    RopeCursor(std::shared_ptr<RopeNode> l, int64_t off, int64_t pos, int64_t ver)
        : leaf(std::move(l)), offset(off), doc_pos(pos), version(ver) {}
};

struct SplitPair {
    std::shared_ptr<RopeNode> left;
    std::shared_ptr<RopeNode> right;

    SplitPair(std::shared_ptr<RopeNode> l, std::shared_ptr<RopeNode> r)
        : left(std::move(l)), right(std::move(r)) {}
};

struct RopeStats {
    int64_t splices = 0;
    int64_t splits = 0;
    int64_t concats = 0;
    int64_t rotations = 0;
    int64_t cursor_seeks = 0;
    int64_t cursor_steps = 0;
    int64_t leaf_hops = 0;
    int64_t bytes_read = 0;
    int64_t bytes_inserted = 0;
    int64_t bytes_deleted = 0;
};

inline std::shared_ptr<RopeNode> req_node(const std::shared_ptr<RopeNode>& n) {
    if (!n) giveup("Unexpected null RopeNode pointer in rope_cursor_editor");
    return n;
}

inline int64_t rope_len(const std::shared_ptr<RopeNode>& n) {
    if (!n) return 0;
    return n->total_len;
}

inline int64_t rope_height(const std::shared_ptr<RopeNode>& n) {
    if (!n) return 0;
    return n->height;
}

inline void refresh_internal(const std::shared_ptr<RopeNode>& n) {
    int64_t l_len = rope_len(n->left);
    int64_t r_len = rope_len(n->right);
    n->weight = l_len;
    n->total_len = l_len + r_len;
    n->height = 1 + max_int(rope_height(n->left), rope_height(n->right));
}

std::shared_ptr<RopeNode> make_leaf(std::vector<int64_t> data) {
    return std::make_shared<RopeNode>(true, std::move(data));
}

std::shared_ptr<RopeNode> make_internal(const std::shared_ptr<RopeNode>& l, const std::shared_ptr<RopeNode>& r) {
    auto p = std::make_shared<RopeNode>(false, std::vector<int64_t>{});
    p->left = l;
    p->right = r;
    l->parent = p;
    r->parent = p;
    refresh_internal(p);
    return p;
}

inline void clear_links(const std::shared_ptr<RopeNode>& n) {
    n->left.reset();
    n->right.reset();
    n->parent.reset();
}

std::shared_ptr<RopeNode> rotate_left(const std::shared_ptr<RopeNode>& x, RopeStats& stats) {
    auto y = req_node(x->right);
    auto b = y->left;
    y->parent = x->parent;
    y->left = x;
    x->parent = y;
    x->right = b;
    if (b) b->parent = x;
    refresh_internal(x);
    refresh_internal(y);
    stats.rotations++;
    return y;
}

std::shared_ptr<RopeNode> rotate_right(const std::shared_ptr<RopeNode>& y, RopeStats& stats) {
    auto x = req_node(y->left);
    auto b = x->right;
    x->parent = y->parent;
    x->right = y;
    y->parent = x;
    y->left = b;
    if (b) b->parent = y;
    refresh_internal(y);
    refresh_internal(x);
    stats.rotations++;
    return x;
}

std::shared_ptr<RopeNode> balance_internal(const std::shared_ptr<RopeNode>& n, RopeStats& stats) {
    refresh_internal(n);
    int64_t bf = rope_height(n->left) - rope_height(n->right);
    if (bf > 1) {
        auto l = req_node(n->left);
        if (!l->is_leaf && rope_height(l->left) < rope_height(l->right)) {
            auto nl = rotate_left(l, stats);
            n->left = nl;
            nl->parent = n;
        }
        return rotate_right(n, stats);
    }
    if (bf < -1) {
        auto r = req_node(n->right);
        if (!r->is_leaf && rope_height(r->right) < rope_height(r->left)) {
            auto nr = rotate_right(r, stats);
            n->right = nr;
            nr->parent = n;
        }
        return rotate_left(n, stats);
    }
    return n;
}

std::shared_ptr<RopeNode> concat_ropes(
    const std::shared_ptr<RopeNode>& a,
    const std::shared_ptr<RopeNode>& b,
    RopeStats& stats
) {
    if (!a) {
        if (b) b->parent.reset();
        return b;
    }
    if (!b) {
        a->parent.reset();
        return a;
    }
    stats.concats++;
    int64_t ha = a->height;
    int64_t hb = b->height;
    if (ha >= hb - 1 && ha <= hb + 1) {
        auto p = make_internal(a, b);
        p->parent.reset();
        return p;
    }
    if (ha > hb + 1) {
        auto r_child = a->right;
        auto l_child = a->left;
        clear_links(a);
        auto merged_r = req_node(concat_ropes(r_child, b, stats));
        auto ln = req_node(l_child);
        a->left = ln;
        a->right = merged_r;
        ln->parent = a;
        merged_r->parent = a;
        auto res = balance_internal(a, stats);
        res->parent.reset();
        return res;
    }
    auto l_child = b->left;
    auto r_child = b->right;
    clear_links(b);
    auto merged_l = req_node(concat_ropes(a, l_child, stats));
    auto rn = req_node(r_child);
    b->left = merged_l;
    b->right = rn;
    merged_l->parent = b;
    rn->parent = b;
    auto res = balance_internal(b, stats);
    res->parent.reset();
    return res;
}

SplitPair split_rope(const std::shared_ptr<RopeNode>& root, int64_t pos, RopeStats& stats) {
    if (!root) return SplitPair(nullptr, nullptr);
    stats.splits++;
    if (pos <= 0) {
        root->parent.reset();
        return SplitPair(nullptr, root);
    }
    if (pos >= root->total_len) {
        root->parent.reset();
        return SplitPair(root, nullptr);
    }
    if (root->is_leaf) {
        std::vector<int64_t> left_data;
        std::vector<int64_t> right_data;
        left_data.reserve(static_cast<size_t>(pos));
        right_data.reserve(root->data.size() - static_cast<size_t>(pos));
        for (int64_t i = 0; i < pos; ++i) {
            left_data.push_back(root->data[static_cast<size_t>(i)]);
        }
        for (size_t i = static_cast<size_t>(pos); i < root->data.size(); ++i) {
            right_data.push_back(root->data[i]);
        }
        clear_links(root);
        return SplitPair(make_leaf(std::move(left_data)), make_leaf(std::move(right_data)));
    }
    auto l = root->left;
    auto r = root->right;
    int64_t w = root->weight;
    clear_links(root);
    if (l) l->parent.reset();
    if (r) r->parent.reset();
    if (pos < w) {
        auto sp = split_rope(l, pos, stats);
        auto new_r = concat_ropes(sp.right, r, stats);
        return SplitPair(sp.left, new_r);
    }
    if (pos == w) {
        return SplitPair(l, r);
    }
    auto sp = split_rope(r, pos - w, stats);
    auto new_l = concat_ropes(l, sp.left, stats);
    return SplitPair(new_l, sp.right);
}

std::shared_ptr<RopeNode> leftmost_leaf(const std::shared_ptr<RopeNode>& n) {
    auto cur = n;
    while (!cur->is_leaf) cur = req_node(cur->left);
    return cur;
}

std::shared_ptr<RopeNode> rightmost_leaf(const std::shared_ptr<RopeNode>& n) {
    auto cur = n;
    while (!cur->is_leaf) cur = req_node(cur->right);
    return cur;
}

std::shared_ptr<RopeNode> next_leaf(const std::shared_ptr<RopeNode>& leaf) {
    auto cur = leaf;
    while (cur->parent) {
        auto p = req_node(cur->parent);
        if (p->left == cur && p->right) {
            return leftmost_leaf(p->right);
        }
        cur = p;
    }
    return nullptr;
}

std::shared_ptr<RopeNode> prev_leaf(const std::shared_ptr<RopeNode>& leaf) {
    auto cur = leaf;
    while (cur->parent) {
        auto p = req_node(cur->parent);
        if (p->right == cur && p->left) {
            return rightmost_leaf(p->left);
        }
        cur = p;
    }
    return nullptr;
}

std::shared_ptr<RopeCursor> seek_cursor(
    const std::shared_ptr<RopeNode>& root,
    int64_t pos,
    int64_t version,
    RopeStats& stats
) {
    stats.cursor_seeks++;
    auto cur = root;
    int64_t rem = pos;
    if (rem < 0) rem = 0;
    if (rem >= root->total_len) rem = root->total_len - 1;
    while (!cur->is_leaf) {
        if (rem < cur->weight) {
            cur = req_node(cur->left);
        } else {
            rem -= cur->weight;
            cur = req_node(cur->right);
        }
    }
    return std::make_shared<RopeCursor>(cur, rem, pos, version);
}

std::shared_ptr<RopeCursor> step_cursor_forward(const std::shared_ptr<RopeCursor>& c, RopeStats& stats) {
    stats.cursor_steps++;
    int64_t next_off = c->offset + 1;
    if (next_off < static_cast<int64_t>(c->leaf->data.size())) {
        return std::make_shared<RopeCursor>(c->leaf, next_off, c->doc_pos + 1, c->version);
    }
    auto nl = next_leaf(c->leaf);
    if (!nl) return nullptr;
    stats.leaf_hops++;
    return std::make_shared<RopeCursor>(nl, 0, c->doc_pos + 1, c->version);
}

std::shared_ptr<RopeCursor> step_cursor_backward(const std::shared_ptr<RopeCursor>& c, RopeStats& stats) {
    stats.cursor_steps++;
    if (c->offset > 0) {
        return std::make_shared<RopeCursor>(c->leaf, c->offset - 1, c->doc_pos - 1, c->version);
    }
    auto pl = prev_leaf(c->leaf);
    if (!pl) return nullptr;
    stats.leaf_hops++;
    return std::make_shared<RopeCursor>(pl, static_cast<int64_t>(pl->data.size()) - 1, c->doc_pos - 1, c->version);
}

std::vector<int64_t> make_chunk(LehmerRng& rng, int64_t chunk_len) {
    std::vector<int64_t> data;
    data.reserve(static_cast<size_t>(chunk_len));
    for (int64_t i = 0; i < chunk_len; ++i) {
        data.push_back(32 + rng.next_mod(95));
    }
    return data;
}

std::shared_ptr<RopeNode> build_balanced_rope(
    const std::vector<std::shared_ptr<RopeNode>>& leaves,
    int64_t lo,
    int64_t hi,
    RopeStats& stats
) {
    if (lo + 1 == hi) {
        auto leaf = leaves[static_cast<size_t>(lo)];
        leaf->parent.reset();
        return leaf;
    }
    int64_t mid = lo + (hi - lo) / 2;
    auto l = build_balanced_rope(leaves, lo, mid, stats);
    auto r = build_balanced_rope(leaves, mid, hi, stats);
    stats.concats++;
    return make_internal(l, r);
}

int64_t verify_rope(const std::shared_ptr<RopeNode>& root, int64_t expected_len) {
    if (root->parent) {
        giveup("Rope root has non-null parent in rope_cursor_editor");
    }
    std::vector<std::shared_ptr<RopeNode>> stack;
    stack.push_back(root);
    size_t sp = 1;
    int64_t leaf_bytes = 0;
    int64_t h = 41;

    while (sp > 0) {
        sp--;
        auto n = stack[sp];
        if (n->is_leaf) {
            int64_t ln = static_cast<int64_t>(n->data.size());
            if (ln <= 0 || n->weight != ln || n->total_len != ln || n->height != 1) {
                giveup("Leaf metadata mismatch in rope_cursor_editor");
            }
            leaf_bytes += ln;
            h = mix_hash(h, ln);
            h = mix_hash(h, n->data[0]);
            h = mix_hash(h, n->data[static_cast<size_t>(ln - 1)]);
        } else {
            auto l = req_node(n->left);
            auto r = req_node(n->right);
            if (l->parent != n || r->parent != n) {
                giveup("Rope parent symmetry violated in rope_cursor_editor");
            }
            if (n->weight != l->total_len || n->total_len != l->total_len + r->total_len) {
                giveup("Rope weight/total_len mismatch in rope_cursor_editor");
            }
            int64_t hl = l->height;
            int64_t hr = r->height;
            int64_t bf = hl - hr;
            if (bf < -2 || bf > 2 || n->height != 1 + max_int(hl, hr)) {
                giveup("Rope balance/height violated in rope_cursor_editor");
            }
            if (sp < stack.size()) stack[sp] = r;
            else stack.push_back(r);
            sp++;
            if (sp < stack.size()) stack[sp] = l;
            else stack.push_back(l);
            sp++;
        }
    }

    if (leaf_bytes != expected_len || leaf_bytes != root->total_len) {
        giveup("Rope total byte length mismatch in rope_cursor_editor");
    }
    return h;
}

void teardown_rope(std::shared_ptr<RopeNode>& root) {
    if (!root) return;
    std::vector<std::shared_ptr<RopeNode>> stack;
    stack.push_back(std::move(root));
    while (!stack.empty()) {
        auto n = std::move(stack.back());
        stack.pop_back();
        if (n->left) stack.push_back(n->left);
        if (n->right) stack.push_back(n->right);
        clear_links(n);
    }
}

int64_t run_once(
    int64_t init_leaves,
    int64_t leaf_cap,
    int64_t epochs,
    int64_t splices_per_epoch,
    int64_t cursor_ops_per_epoch,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    RopeStats stats;

    std::vector<std::shared_ptr<RopeNode>> init_list;
    init_list.reserve(static_cast<size_t>(init_leaves));
    for (int64_t i = 0; i < init_leaves; ++i) {
        init_list.push_back(make_leaf(make_chunk(rng, leaf_cap)));
    }
    std::shared_ptr<RopeNode> root = build_balanced_rope(init_list, 0, init_leaves, stats);
    init_list.clear();
    int64_t doc_len = rope_len(root);
    int64_t t1 = now_ns();

    int64_t chk = 71;
    int64_t version = 1;
    int64_t min_doc = leaf_cap * 2;
    if (min_doc < 8) min_doc = 8;

    for (int64_t ep = 0; ep < epochs; ++ep) {
        for (int64_t s = 0; s < splices_per_epoch; ++s) {
            int64_t max_del = leaf_cap + 2;
            if (doc_len <= min_doc + max_del) max_del = 0;
            int64_t del_len = 0;
            if (max_del > 0) del_len = rng.next_mod(max_del);
            int64_t max_pos = doc_len - del_len;
            int64_t pos = rng.next_mod(max_pos + 1);
            int64_t ins_len = 2 + rng.next_mod(leaf_cap);
            auto ins_leaf = make_leaf(make_chunk(rng, ins_len));

            auto sp1 = split_rope(root, pos, stats);
            auto sp2 = split_rope(sp1.right, del_len, stats);
            auto left_mid = concat_ropes(sp1.left, ins_leaf, stats);
            root = concat_ropes(left_mid, sp2.right, stats);

            doc_len = doc_len - del_len + ins_len;
            stats.splices++;
            stats.bytes_deleted += del_len;
            stats.bytes_inserted += ins_len;
            version++;
        }

        auto rn = req_node(root);
        int64_t steps_done = 0;
        while (steps_done < cursor_ops_per_epoch) {
            int64_t start_pos = rng.next_mod(doc_len);
            auto cur = seek_cursor(rn, start_pos, version, stats);
            bool dir_fwd = (rng.next_mod(2) == 0);
            int64_t burst = 8 + rng.next_mod(24);
            int64_t b = 0;
            while (b < burst && steps_done < cursor_ops_per_epoch && cur) {
                auto c = cur;
                int64_t byte_val = c->leaf->data[static_cast<size_t>(c->offset)];
                stats.bytes_read++;
                chk = mix_hash(chk, byte_val + (c->doc_pos & 15));
                if (dir_fwd) cur = step_cursor_forward(c, stats);
                else cur = step_cursor_backward(c, stats);
                b++;
                steps_done++;
            }
        }
        chk = mix_hash(chk, doc_len + ep);
    }

    int64_t rope_hash = verify_rope(req_node(root), doc_len);
    chk = mix_hash(chk, rope_hash);
    chk = mix_hash(chk, doc_len);
    chk = mix_hash(chk, stats.splices);
    chk = mix_hash(chk, stats.splits);
    chk = mix_hash(chk, stats.concats);
    chk = mix_hash(chk, stats.rotations);
    chk = mix_hash(chk, stats.cursor_seeks);
    chk = mix_hash(chk, stats.cursor_steps);
    chk = mix_hash(chk, stats.leaf_hops);
    chk = mix_hash(chk, stats.bytes_read);
    int64_t t2 = now_ns();

    int64_t final_height = rope_height(root);
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_rope(root);
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << doc_len << " "
                  << final_height << " "
                  << stats.splices << " "
                  << stats.splits << " "
                  << stats.concats << " "
                  << stats.rotations << " "
                  << stats.cursor_seeks << " "
                  << stats.cursor_steps << " "
                  << stats.leaf_hops << " "
                  << stats.bytes_read << " "
                  << stats.bytes_inserted << "\n";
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
    int64_t init_leaves = clamp_int(arg_or_default(argc, argv, 3, 1024), 4, 100000);
    int64_t leaf_cap = clamp_int(arg_or_default(argc, argv, 4, 16), 4, 256);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 5, 16), 1, 200);
    int64_t splices_per_epoch = clamp_int(arg_or_default(argc, argv, 6, 64), 1, 10000);
    int64_t cursor_ops_per_epoch = clamp_int(arg_or_default(argc, argv, 7, 2048), 4, 1000000);
    int64_t seed = arg_or_default(argc, argv, 8, 19951201);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(init_leaves, leaf_cap, epochs, splices_per_epoch, cursor_ops_per_epoch, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in rope_cursor_editor");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(init_leaves, leaf_cap, epochs, splices_per_epoch, cursor_ops_per_epoch, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in rope_cursor_editor");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << init_leaves << " " << leaf_cap << " "
              << epochs << " " << splices_per_epoch << " " << cursor_ops_per_epoch << " "
              << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
