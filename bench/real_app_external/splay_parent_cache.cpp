// External Benchmark (Group A-3, C++17 Reference): Sleator-Tarjan Splay Tree LRU Cache
//
// Bit-for-bit parity counterpart to `splay_parent_cache.tq`.
// Uses `std::shared_ptr` across all bidirectional links (`left`, `right`,
// `parent`, `lru_prev`, `lru_next`, `entry <-> owner`) with explicit manual
// cycle breaking on eviction/erase and drop so zero memory leaks occur.
//
// External provenance:
//   - Sleator & Tarjan, JACM 32(3):652-686, July 1985 (DOI: 10.1145/3828.3835).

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

struct SplayNode;

struct CacheEntry {
    int64_t value;
    int64_t version;
    std::shared_ptr<SplayNode> owner;

    CacheEntry(int64_t v, int64_t ver) : value(v), version(ver) {}
};

struct SplayNode {
    int64_t key;
    std::shared_ptr<SplayNode> left;
    std::shared_ptr<SplayNode> right;
    std::shared_ptr<SplayNode> parent;
    std::shared_ptr<SplayNode> lru_prev;
    std::shared_ptr<SplayNode> lru_next;
    std::shared_ptr<CacheEntry> entry;

    SplayNode(int64_t k, std::shared_ptr<CacheEntry> e) : key(k), entry(std::move(e)) {}
};

struct CacheStats {
    int64_t hits = 0;
    int64_t misses = 0;
    int64_t puts = 0;
    int64_t updates = 0;
    int64_t evictions = 0;
    int64_t erases = 0;
    int64_t erase_misses = 0;
    int64_t rotations = 0;
    int64_t zigs = 0;
    int64_t zig_zigs = 0;
    int64_t zig_zags = 0;
    int64_t value_sum = 0;
};

inline std::shared_ptr<SplayNode> req_node(const std::shared_ptr<SplayNode>& n) {
    if (!n) giveup("Unexpected null SplayNode pointer");
    return n;
}

struct SplayCache {
    std::shared_ptr<SplayNode> root;
    std::shared_ptr<SplayNode> lru_head;
    int64_t capacity;
    int64_t size = 0;
    int64_t next_version = 1;
    CacheStats& stats;

    SplayCache(int64_t cap, CacheStats& st) : capacity(cap), stats(st) {
        auto sentinel_entry = std::make_shared<CacheEntry>(0, 0);
        auto sentinel = std::make_shared<SplayNode>(-1, sentinel_entry);
        sentinel_entry->owner = sentinel;
        sentinel->lru_prev = sentinel;
        sentinel->lru_next = sentinel;
        lru_head = std::move(sentinel);
    }

    void lru_push_front(const std::shared_ptr<SplayNode>& node) {
        auto first = req_node(lru_head->lru_next);
        node->lru_prev = lru_head;
        node->lru_next = first;
        first->lru_prev = node;
        lru_head->lru_next = node;
    }

    void lru_unlink(const std::shared_ptr<SplayNode>& node) {
        auto p = req_node(node->lru_prev);
        auto n = req_node(node->lru_next);
        p->lru_next = n;
        n->lru_prev = p;
        node->lru_prev.reset();
        node->lru_next.reset();
    }

    void lru_move_front(const std::shared_ptr<SplayNode>& node) {
        if (req_node(lru_head->lru_next) == node) return;
        lru_unlink(node);
        lru_push_front(node);
    }

    void rotate_up(const std::shared_ptr<SplayNode>& x) {
        auto p = req_node(x->parent);
        auto g = p->parent;
        if (p->left == x) {
            auto b = x->right;
            x->right = p;
            p->left = b;
            if (b) b->parent = p;
        } else {
            auto b = x->left;
            x->left = p;
            p->right = b;
            if (b) b->parent = p;
        }
        x->parent = g;
        p->parent = x;
        if (!g) {
            root = x;
        } else if (g->left == p) {
            g->left = x;
        } else {
            g->right = x;
        }
        stats.rotations++;
    }

    void splay(const std::shared_ptr<SplayNode>& x) {
        while (x->parent) {
            auto p = x->parent;
            auto g = p->parent;
            if (!g) {
                stats.zigs++;
                rotate_up(x);
            } else if ((g->left == p && p->left == x) || (g->right == p && p->right == x)) {
                stats.zig_zigs++;
                rotate_up(p);
                rotate_up(x);
            } else {
                stats.zig_zags++;
                rotate_up(x);
                rotate_up(x);
            }
        }
    }

    std::shared_ptr<SplayNode> find_and_splay(int64_t key) {
        auto cur = root;
        std::shared_ptr<SplayNode> last;
        while (cur) {
            last = cur;
            if (key == cur->key) {
                splay(cur);
                return cur;
            }
            if (key < cur->key) cur = cur->left;
            else cur = cur->right;
        }
        if (last) splay(last);
        return nullptr;
    }

    void detach_node(const std::shared_ptr<SplayNode>& victim) {
        splay(victim);
        auto left_sub = victim->left;
        auto right_sub = victim->right;
        victim->left.reset();
        victim->right.reset();
        victim->parent.reset();

        if (!left_sub) {
            root = right_sub;
            if (right_sub) right_sub->parent.reset();
        } else if (!right_sub) {
            root = left_sub;
            left_sub->parent.reset();
        } else {
            left_sub->parent.reset();
            right_sub->parent.reset();
            root = left_sub;
            auto max_left = left_sub;
            while (max_left->right) max_left = max_left->right;
            splay(max_left);
            max_left->right = right_sub;
            right_sub->parent = max_left;
        }
        lru_unlink(victim);
        size--;
        // Manual cycle breaking for detached 2-cycle in C++17 std::shared_ptr.
        if (victim->entry) {
            victim->entry->owner.reset();
            victim->entry.reset();
        }
    }

    int64_t get(int64_t key) {
        auto found = find_and_splay(key);
        if (!found) {
            stats.misses++;
            return -1;
        }
        lru_move_front(found);
        stats.hits++;
        int64_t val = found->entry->value;
        stats.value_sum = (stats.value_sum + val) & MASK30;
        return val;
    }

    void put(int64_t key, int64_t val) {
        int64_t ver = next_version++;
        if (!root) {
            auto ent = std::make_shared<CacheEntry>(val, ver);
            auto n = std::make_shared<SplayNode>(key, ent);
            ent->owner = n;
            root = n;
            lru_push_front(n);
            size = 1;
            stats.puts++;
            return;
        }

        auto found = find_and_splay(key);
        if (found) {
            found->entry->value = val;
            found->entry->version = ver;
            lru_move_front(found);
            stats.updates++;
            return;
        }

        auto r = req_node(root);
        auto ent = std::make_shared<CacheEntry>(val, ver);
        auto n = std::make_shared<SplayNode>(key, ent);
        ent->owner = n;
        if (key < r->key) {
            n->left = r->left;
            if (n->left) n->left->parent = n;
            n->right = r;
            r->left.reset();
            r->parent = n;
        } else {
            n->right = r->right;
            if (n->right) n->right->parent = n;
            n->left = r;
            r->right.reset();
            r->parent = n;
        }
        root = n;
        lru_push_front(n);
        size++;
        stats.puts++;

        if (size > capacity) {
            auto victim = req_node(lru_head->lru_prev);
            detach_node(victim);
            stats.evictions++;
        }
    }

    bool erase(int64_t key) {
        auto found = find_and_splay(key);
        if (!found) {
            stats.erase_misses++;
            return false;
        }
        detach_node(found);
        stats.erases++;
        return true;
    }

    void teardown() {
        auto cur = lru_head->lru_next;
        while (cur && cur != lru_head) {
            auto nxt = cur->lru_next;
            cur->left.reset();
            cur->right.reset();
            cur->parent.reset();
            cur->lru_prev.reset();
            cur->lru_next.reset();
            if (cur->entry) {
                cur->entry->owner.reset();
                cur->entry.reset();
            }
            cur = nxt;
        }
        if (lru_head->entry) {
            lru_head->entry->owner.reset();
            lru_head->entry.reset();
        }
        lru_head->lru_prev.reset();
        lru_head->lru_next.reset();
        root.reset();
        size = 0;
    }
};

int64_t verify_cache(const SplayCache& cache) {
    if (cache.size > cache.capacity || cache.size < 0) {
        giveup("Cache size out of bounds in splay_parent_cache");
    }
    if (cache.root && cache.root->parent) {
        giveup("Splay root has non-null parent in splay_parent_cache");
    }

    std::vector<std::shared_ptr<SplayNode>> stack;
    size_t sp = 0;
    auto cur = cache.root;
    int64_t prev_key = -1;
    bool have_prev = false;
    int64_t tree_count = 0;
    int64_t h = 23;

    while (cur || sp > 0) {
        while (cur) {
            if (sp < stack.size()) stack[sp] = cur;
            else stack.push_back(cur);
            sp++;
            if (cur->left && cur->left->parent != cur) {
                giveup("Left child parent symmetry violated in splay_parent_cache");
            }
            if (cur->right && cur->right->parent != cur) {
                giveup("Right child parent symmetry violated in splay_parent_cache");
            }
            if (!cur->entry || cur->entry->owner != cur) {
                giveup("CacheEntry owner symmetry violated in splay_parent_cache");
            }
            cur = cur->left;
        }
        sp--;
        auto node = stack[sp];
        if (have_prev && node->key <= prev_key) {
            giveup("BST strict ordering violated in splay_parent_cache");
        }
        prev_key = node->key;
        have_prev = true;
        tree_count++;
        h = mix_hash(h, node->key);
        h = mix_hash(h, node->entry->value);
        cur = node->right;
    }

    if (tree_count != cache.size) {
        giveup("Tree node count != cache.size in splay_parent_cache");
    }

    int64_t lru_count = 0;
    auto lcur = req_node(cache.lru_head->lru_next);
    auto prev_l = cache.lru_head;
    while (lcur != cache.lru_head) {
        if (lcur->lru_prev != prev_l) {
            giveup("LRU prev link symmetry violated in splay_parent_cache");
        }
        lru_count++;
        if (lru_count > cache.size) {
            giveup("LRU ring exceeded cache.size in splay_parent_cache");
        }
        if (lru_count <= 16 || (lru_count % 64) == 0) {
            h = mix_hash(h, lcur->key);
        }
        prev_l = lcur;
        lcur = req_node(lcur->lru_next);
    }
    if (cache.lru_head->lru_prev != prev_l) {
        giveup("LRU sentinel prev link mismatch in splay_parent_cache");
    }
    if (lru_count != cache.size) {
        giveup("LRU node count != cache.size in splay_parent_cache");
    }

    return h;
}

int64_t draw_key(LehmerRng& rng, int64_t key_space, int64_t hot_base, int64_t hot_span) {
    int64_t pick = rng.next_mod(100);
    if (pick < 80) return (hot_base + rng.next_mod(hot_span)) % key_space;
    return rng.next_mod(key_space);
}

int64_t run_once(
    int64_t capacity,
    int64_t key_space,
    int64_t ops,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    CacheStats stats;
    SplayCache cache(capacity, stats);

    int64_t init_fill = capacity / 2;
    for (int64_t i = 0; i < init_fill; ++i) {
        int64_t k = rng.next_mod(key_space);
        cache.put(k, (k * 37 + i + 11) & MASK30);
    }
    int64_t t1 = now_ns();

    int64_t hot_span = capacity / 4;
    if (hot_span < 8) hot_span = 8;
    if (hot_span > key_space) hot_span = key_space;
    int64_t phase_len = ops / 4;
    if (phase_len < 1) phase_len = 1;
    int64_t hot_base = 0;
    int64_t shift_step = key_space / 3;
    if (shift_step < 1) shift_step = 1;

    int64_t chk = 67;
    for (int64_t step = 0; step < ops; ++step) {
        if (step > 0 && (step % phase_len) == 0) {
            hot_base = (hot_base + shift_step) % key_space;
            chk = mix_hash(chk, cache.size);
            chk = mix_hash(chk, stats.evictions);
        }
        int64_t op_roll = rng.next_mod(100);
        int64_t k = draw_key(rng, key_space, hot_base, hot_span);
        if (op_roll < 60) {
            int64_t v = cache.get(k);
            if (v >= 0 && (step % 32) == 0) chk = mix_hash(chk, v);
        } else if (op_roll < 90) {
            int64_t v = (k * 131 + step * 17 + 7) & MASK30;
            cache.put(k, v);
        } else {
            cache.erase(k);
        }
    }

    int64_t tree_hash = verify_cache(cache);
    chk = mix_hash(chk, tree_hash);
    chk = mix_hash(chk, cache.size);
    chk = mix_hash(chk, stats.hits);
    chk = mix_hash(chk, stats.misses);
    chk = mix_hash(chk, stats.puts);
    chk = mix_hash(chk, stats.updates);
    chk = mix_hash(chk, stats.evictions);
    chk = mix_hash(chk, stats.erases);
    chk = mix_hash(chk, stats.rotations);
    chk = mix_hash(chk, stats.zigs);
    chk = mix_hash(chk, stats.zig_zigs);
    chk = mix_hash(chk, stats.zig_zags);
    chk = mix_hash(chk, stats.value_sum);
    int64_t t2 = now_ns();

    int64_t final_size = cache.size;
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    cache.teardown();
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
                  << stats.hits << " "
                  << stats.misses << " "
                  << stats.puts << " "
                  << stats.updates << " "
                  << stats.evictions << " "
                  << stats.erases << " "
                  << stats.rotations << " "
                  << stats.zig_zigs << " "
                  << stats.zig_zags << " "
                  << stats.value_sum << "\n";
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
    int64_t capacity = clamp_int(arg_or_default(argc, argv, 3, 4096), 16, 200000);
    int64_t key_space = clamp_int(arg_or_default(argc, argv, 4, 16384), 16, 1000000);
    int64_t ops = clamp_int(arg_or_default(argc, argv, 5, 120000), 100, 2000000);
    int64_t seed = arg_or_default(argc, argv, 6, 19850701);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(capacity, key_space, ops, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in splay_parent_cache");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(capacity, key_space, ops, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in splay_parent_cache");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << capacity << " " << key_space << " "
              << ops << " " << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
