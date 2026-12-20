// External Benchmark (Group A-1, C++17 Reference): Olden / JOlden `MST`
//
// Bit-for-bit parity counterpart to `jolden_mst.tq`.
// Uses `std::shared_ptr` across all cyclic graph links (`Vertex`, `HashEntry`,
// twin `EdgeNode` 2-cycles, `mst_parent`, circular doubly-linked `next`/`prev`)
// with explicit manual cycle breaking (`teardown_vertex`, `teardown_graph`)
// so zero memory leaks occur.
//
// External provenance:
//   - Rogers, Carlisle, Reppy & Hendren, ACM TOPLAS 17(2):233-263, March 1995.
//   - Cahoon & McKinley, PACT '01, pp. 280-291, 2001 (DOI: 10.1109/PACT.2001.953309).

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
constexpr int64_t WEIGHT_MAX = 10000LL;
constexpr int64_t INF_DIST = 1000000000LL;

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

struct Vertex;
struct EdgeNode;
struct HashEntry;

struct EdgeNode {
    std::shared_ptr<Vertex> u;
    std::shared_ptr<Vertex> v;
    int64_t weight;
    std::shared_ptr<EdgeNode> rev;

    EdgeNode(std::shared_ptr<Vertex> u_, std::shared_ptr<Vertex> v_, int64_t w)
        : u(std::move(u_)), v(std::move(v_)), weight(w) {}
};

struct HashEntry {
    std::shared_ptr<Vertex> key;
    std::shared_ptr<EdgeNode> edge;
    std::shared_ptr<HashEntry> next;

    HashEntry(std::shared_ptr<Vertex> k, std::shared_ptr<EdgeNode> e, std::shared_ptr<HashEntry> n)
        : key(std::move(k)), edge(std::move(e)), next(std::move(n)) {}
};

struct HashBucket {
    std::shared_ptr<HashEntry> head;
};

inline std::shared_ptr<EdgeNode> req_edge(const std::shared_ptr<EdgeNode>& e) {
    if (!e) giveup("Unexpected null EdgeNode pointer");
    return e;
}

inline std::shared_ptr<Vertex> req_vert(const std::shared_ptr<Vertex>& v) {
    if (!v) giveup("Unexpected null Vertex pointer");
    return v;
}

struct HashTable {
    int64_t mask;
    int64_t count = 0;
    std::vector<std::shared_ptr<HashBucket>> buckets;

    explicit HashTable(int64_t bucket_pow2) {
        int64_t size = int64_t{1} << bucket_pow2;
        mask = size - 1;
        buckets.reserve(static_cast<size_t>(size));
        for (int64_t i = 0; i < size; ++i) {
            buckets.push_back(std::make_shared<HashBucket>());
        }
    }

    int64_t bucket_index(int64_t key_id) const {
        int64_t h = ((key_id & MASK30) * 265443576LL) & MASK30;
        return h & mask;
    }

    std::shared_ptr<EdgeNode> lookup(const std::shared_ptr<Vertex>& key) const;
    void put(const std::shared_ptr<Vertex>& key, const std::shared_ptr<EdgeNode>& edge);
    bool remove(const std::shared_ptr<Vertex>& key);
};

struct Vertex {
    int64_t id;
    int64_t slot;
    int64_t epoch;
    int64_t mindist = INF_DIST;
    bool in_mst = false;
    bool replaced = false;
    std::shared_ptr<Vertex> next;
    std::shared_ptr<Vertex> prev;
    std::shared_ptr<Vertex> mst_parent;
    std::shared_ptr<HashTable> neighbors;

    Vertex(int64_t id_, int64_t slot_, int64_t epoch_, int64_t bucket_pow2)
        : id(id_),
          slot(slot_),
          epoch(epoch_),
          neighbors(std::make_shared<HashTable>(bucket_pow2)) {}
};

std::shared_ptr<EdgeNode> HashTable::lookup(const std::shared_ptr<Vertex>& key) const {
    int64_t idx = bucket_index(key->id);
    auto cur = buckets[static_cast<size_t>(idx)]->head;
    while (cur) {
        if (cur->key == key) return cur->edge;
        cur = cur->next;
    }
    return nullptr;
}

void HashTable::put(const std::shared_ptr<Vertex>& key, const std::shared_ptr<EdgeNode>& edge) {
    int64_t idx = bucket_index(key->id);
    auto& b = buckets[static_cast<size_t>(idx)];
    auto cur = b->head;
    while (cur) {
        if (cur->key == key) {
            cur->edge = edge;
            return;
        }
        cur = cur->next;
    }
    b->head = std::make_shared<HashEntry>(key, edge, b->head);
    count++;
}

bool HashTable::remove(const std::shared_ptr<Vertex>& key) {
    int64_t idx = bucket_index(key->id);
    auto& b = buckets[static_cast<size_t>(idx)];
    std::shared_ptr<HashEntry> prev;
    auto cur = b->head;
    while (cur) {
        if (cur->key == key) {
            if (!prev) b->head = cur->next;
            else prev->next = cur->next;
            count--;
            return true;
        }
        prev = cur;
        cur = cur->next;
    }
    return false;
}

void teardown_vertex(const std::shared_ptr<Vertex>& v) {
    v->next.reset();
    v->prev.reset();
    v->mst_parent.reset();
    if (v->neighbors) {
        for (auto& b : v->neighbors->buckets) {
            auto cur = b->head;
            while (cur) {
                auto nxt = cur->next;
                if (cur->edge) {
                    if (cur->edge->rev) {
                        cur->edge->rev->rev.reset();
                        cur->edge->rev->u.reset();
                        cur->edge->rev->v.reset();
                        cur->edge->rev.reset();
                    }
                    cur->edge->u.reset();
                    cur->edge->v.reset();
                    cur->edge.reset();
                }
                cur->key.reset();
                cur->next.reset();
                cur = nxt;
            }
            b->head.reset();
        }
        v->neighbors->buckets.clear();
        v->neighbors->count = 0;
        v->neighbors.reset();
    }
}

struct MstStats {
    int64_t edges_created = 0;
    int64_t edges_removed = 0;
    int64_t edges_reweighted = 0;
    int64_t verts_rebuilt = 0;
    int64_t hash_hits = 0;
    int64_t hash_misses = 0;
    int64_t relax_updates = 0;
    int64_t mst_edges_total = 0;
    int64_t last_mst_cost = 0;
};

struct Graph {
    std::vector<std::shared_ptr<Vertex>> verts;
    int64_t num_verts;
    int64_t avg_degree;
    int64_t bucket_pow2;
    int64_t next_vid = 0;
    std::shared_ptr<Vertex> head;

    Graph(int64_t n, int64_t deg, int64_t bpow)
        : num_verts(n), avg_degree(deg), bucket_pow2(bpow) {}
};

int64_t choose_bucket_pow2(int64_t deg) {
    int64_t target = deg * 2;
    if (target < 8) target = 8;
    int64_t p = 3;
    int64_t sz = 8;
    while (sz < target && p < 12) {
        sz *= 2;
        p++;
    }
    return p;
}

bool add_undirected_edge(
    const std::shared_ptr<Vertex>& u,
    const std::shared_ptr<Vertex>& v,
    int64_t weight,
    MstStats& stats
) {
    if (u == v) return false;
    if (u->neighbors->lookup(v)) return false;
    auto e_uv = std::make_shared<EdgeNode>(u, v, weight);
    auto e_vu = std::make_shared<EdgeNode>(v, u, weight);
    e_uv->rev = e_vu;
    e_vu->rev = e_uv;
    u->neighbors->put(v, e_uv);
    v->neighbors->put(u, e_vu);
    stats.edges_created++;
    return true;
}

std::shared_ptr<Graph> build_graph(
    int64_t num_verts,
    int64_t avg_degree,
    LehmerRng& rng,
    MstStats& stats
) {
    int64_t deg = clamp_int(avg_degree, 2, num_verts - 1);
    int64_t bpow = choose_bucket_pow2(deg);
    auto g = std::make_shared<Graph>(num_verts, deg, bpow);
    g->verts.reserve(static_cast<size_t>(num_verts));
    for (int64_t i = 0; i < num_verts; ++i) {
        int64_t vid = g->next_vid++;
        g->verts.push_back(std::make_shared<Vertex>(vid, i, 0, bpow));
    }

    for (int64_t i = 0; i < num_verts; ++i) {
        int64_t j = (i + 1) % num_verts;
        int64_t w = 1 + rng.next_mod(WEIGHT_MAX);
        add_undirected_edge(g->verts[static_cast<size_t>(i)], g->verts[static_cast<size_t>(j)], w, stats);
    }

    if (deg >= num_verts - 1) {
        for (int64_t i = 0; i < num_verts; ++i) {
            for (int64_t j = i + 1; j < num_verts; ++j) {
                int64_t w = 1 + rng.next_mod(WEIGHT_MAX);
                add_undirected_edge(g->verts[static_cast<size_t>(i)], g->verts[static_cast<size_t>(j)], w, stats);
            }
        }
    } else {
        int64_t extra = deg - 2;
        int64_t per_v = extra / 2;
        if (per_v < 1 && extra > 0) per_v = 1;
        for (int64_t i = 0; i < num_verts; ++i) {
            const auto& u = g->verts[static_cast<size_t>(i)];
            int64_t tries = 0;
            int64_t added = 0;
            int64_t max_tries = per_v * 4 + 4;
            while (added < per_v && tries < max_tries) {
                tries++;
                int64_t j = rng.next_mod(num_verts);
                if (j == i) continue;
                int64_t w = 1 + rng.next_mod(WEIGHT_MAX);
                if (add_undirected_edge(u, g->verts[static_cast<size_t>(j)], w, stats)) {
                    added++;
                }
            }
        }
    }

    g->head = g->verts[0];
    return g;
}

int64_t compute_mst(const std::shared_ptr<Graph>& g, MstStats& stats) {
    int64_t n = g->num_verts;
    auto root = g->verts[0];
    root->in_mst = true;
    root->mindist = 0;
    root->mst_parent.reset();
    root->next.reset();
    root->prev.reset();

    auto sentinel = g->verts[1];
    sentinel->in_mst = false;
    sentinel->mindist = INF_DIST;
    sentinel->mst_parent.reset();
    auto prev = sentinel;
    for (int64_t i = 2; i < n; ++i) {
        auto v = g->verts[static_cast<size_t>(i)];
        v->in_mst = false;
        v->mindist = INF_DIST;
        v->mst_parent.reset();
        prev->next = v;
        v->prev = prev;
        prev = v;
    }
    prev->next = sentinel;
    sentinel->prev = prev;

    std::shared_ptr<Vertex> unvisited_head = sentinel;
    int64_t unvisited_count = n - 1;
    auto inserted = root;
    int64_t total_cost = 0;
    int64_t mst_edges = 0;
    int64_t tree_hash = 19;

    while (unvisited_count > 0) {
        auto cur_head = req_vert(unvisited_head);
        auto cur = cur_head;
        std::shared_ptr<Vertex> best;
        int64_t best_dist = INF_DIST;
        int64_t best_id = 1000000000LL;

        int64_t scanned = 0;
        while (scanned < unvisited_count) {
            auto nxt = req_vert(cur->next);
            auto edge_opt = inserted->neighbors->lookup(cur);
            if (edge_opt) {
                stats.hash_hits++;
                if (edge_opt->weight < cur->mindist) {
                    cur->mindist = edge_opt->weight;
                    cur->mst_parent = inserted;
                    stats.relax_updates++;
                }
            } else {
                stats.hash_misses++;
            }

            if (cur->mindist < best_dist || (cur->mindist == best_dist && cur->id < best_id)) {
                best = cur;
                best_dist = cur->mindist;
                best_id = cur->id;
            }
            cur = nxt;
            scanned++;
        }

        if (!best || best_dist >= INF_DIST) {
            giveup("Disconnected graph encountered in jolden_mst");
        }

        auto bv = req_vert(best);
        if (unvisited_count == 1) {
            unvisited_head.reset();
            bv->next.reset();
            bv->prev.reset();
        } else {
            auto bp = req_vert(bv->prev);
            auto bn = req_vert(bv->next);
            bp->next = bn;
            bn->prev = bp;
            if (cur_head == bv) unvisited_head = bn;
            bv->next.reset();
            bv->prev.reset();
        }
        unvisited_count--;

        bv->in_mst = true;
        total_cost += best_dist;
        mst_edges++;
        auto par = req_vert(bv->mst_parent);
        if (!par->in_mst) giveup("MST parent invariant violated in jolden_mst");
        tree_hash = mix_hash(tree_hash, bv->slot);
        tree_hash = mix_hash(tree_hash, par->slot);
        tree_hash = mix_hash(tree_hash, best_dist);
        inserted = bv;
    }

    if (mst_edges != n - 1) giveup("MST edge count != num_verts - 1 in jolden_mst");
    stats.mst_edges_total += mst_edges;
    stats.last_mst_cost = total_cost;
    return mix_hash(tree_hash, total_cost);
}

void reweight_epoch(
    const std::shared_ptr<Graph>& g,
    int64_t ep,
    LehmerRng& rng,
    MstStats& stats
) {
    int64_t n = g->num_verts;
    int64_t step = 4;
    int64_t start = ep % step;
    for (int64_t i = start; i < n; i += step) {
        const auto& u = g->verts[static_cast<size_t>(i)];
        for (const auto& b : u->neighbors->buckets) {
            auto cur = b->head;
            while (cur) {
                auto e = cur->edge;
                if (u->id < e->v->id) {
                    int64_t nw = 1 + rng.next_mod(WEIGHT_MAX);
                    e->weight = nw;
                    req_edge(e->rev)->weight = nw;
                    stats.edges_reweighted++;
                }
                cur = cur->next;
            }
        }
    }
}

void rebuild_subgraph_epoch(
    const std::shared_ptr<Graph>& g,
    int64_t ep,
    LehmerRng& rng,
    MstStats& stats
) {
    int64_t n = g->num_verts;
    int64_t window = n / 8;
    if (window < 4) window = 4;
    if (window > n / 2) window = n / 2;
    int64_t start = (ep * window) % n;

    std::vector<std::shared_ptr<Vertex>> old_list;
    std::vector<int64_t> slots;
    old_list.reserve(static_cast<size_t>(window));
    slots.reserve(static_cast<size_t>(window));
    for (int64_t k = 0; k < window; ++k) {
        int64_t s = (start + k) % n;
        auto old_v = g->verts[static_cast<size_t>(s)];
        old_v->replaced = true;
        old_v->mst_parent.reset();
        old_list.push_back(old_v);
        slots.push_back(s);
    }

    for (int64_t k = 0; k < window; ++k) {
        const auto& old_v = old_list[static_cast<size_t>(k)];
        for (const auto& b : old_v->neighbors->buckets) {
            auto cur = b->head;
            while (cur) {
                auto nbr = cur->edge->v;
                if (!nbr->replaced) {
                    if (nbr->neighbors->remove(old_v)) {
                        stats.edges_removed++;
                    }
                }
                cur = cur->next;
            }
        }
    }

    for (int64_t i = 0; i < n; ++i) {
        g->verts[static_cast<size_t>(i)]->mst_parent.reset();
    }

    for (int64_t k = 0; k < window; ++k) {
        int64_t s = slots[static_cast<size_t>(k)];
        int64_t vid = g->next_vid++;
        g->verts[static_cast<size_t>(s)] = std::make_shared<Vertex>(vid, s, ep, g->bucket_pow2);
        stats.verts_rebuilt++;
    }

    // Manual cycle breaking for detached cyclic vertices in C++17 std::shared_ptr.
    for (auto& old_v : old_list) {
        teardown_vertex(old_v);
    }
    old_list.clear();

    for (int64_t k = 0; k < window; ++k) {
        int64_t s = slots[static_cast<size_t>(k)];
        const auto& u = g->verts[static_cast<size_t>(s)];
        const auto& right = g->verts[static_cast<size_t>((s + 1) % n)];
        const auto& left = g->verts[static_cast<size_t>((s + n - 1) % n)];
        int64_t w1 = 1 + rng.next_mod(WEIGHT_MAX);
        add_undirected_edge(u, right, w1, stats);
        int64_t w2 = 1 + rng.next_mod(WEIGHT_MAX);
        add_undirected_edge(u, left, w2, stats);
    }

    if (g->avg_degree >= n - 1) {
        for (int64_t k = 0; k < window; ++k) {
            const auto& u = g->verts[static_cast<size_t>(slots[static_cast<size_t>(k)])];
            for (int64_t j = 0; j < n; ++j) {
                if (u != g->verts[static_cast<size_t>(j)]) {
                    int64_t w = 1 + rng.next_mod(WEIGHT_MAX);
                    add_undirected_edge(u, g->verts[static_cast<size_t>(j)], w, stats);
                }
            }
        }
    } else {
        int64_t per_v = g->avg_degree - 2;
        if (per_v < 1) per_v = 1;
        for (int64_t k = 0; k < window; ++k) {
            int64_t s = slots[static_cast<size_t>(k)];
            const auto& u = g->verts[static_cast<size_t>(s)];
            int64_t tries = 0;
            int64_t added = 0;
            int64_t max_tries = per_v * 4 + 4;
            while (added < per_v && tries < max_tries) {
                tries++;
                int64_t j = rng.next_mod(n);
                if (j == s) continue;
                int64_t w = 1 + rng.next_mod(WEIGHT_MAX);
                if (add_undirected_edge(u, g->verts[static_cast<size_t>(j)], w, stats)) {
                    added++;
                }
            }
        }
    }

    g->head = g->verts[0];
}

int64_t verify_graph_symmetry(const std::shared_ptr<Graph>& g) {
    int64_t total_entries = 0;
    for (int64_t i = 0; i < g->num_verts; ++i) {
        const auto& u = g->verts[static_cast<size_t>(i)];
        int64_t found = 0;
        for (const auto& b : u->neighbors->buckets) {
            auto cur = b->head;
            while (cur) {
                auto e = cur->edge;
                auto rev = req_edge(e->rev);
                if (e->u != u || rev->u != e->v || rev->v != u || rev->weight != e->weight) {
                    giveup("EdgeNode rev symmetry violated in jolden_mst");
                }
                if (e->v->replaced) {
                    giveup("Live edge points to replaced vertex in jolden_mst");
                }
                found++;
                cur = cur->next;
            }
        }
        if (found != u->neighbors->count) giveup("HashTable count mismatch in jolden_mst");
        total_entries += found;
    }
    return total_entries;
}

void teardown_graph(const std::shared_ptr<Graph>& g) {
    for (auto& v : g->verts) {
        teardown_vertex(v);
    }
    g->verts.clear();
    g->head.reset();
}

int64_t run_once(
    int64_t num_verts,
    int64_t avg_degree,
    int64_t epochs,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    MstStats stats;
    auto g = build_graph(num_verts, avg_degree, rng, stats);
    int64_t t1 = now_ns();

    int64_t chk = 41;
    int64_t init_hash = compute_mst(g, stats);
    chk = mix_hash(chk, init_hash);
    chk = mix_hash(chk, stats.last_mst_cost);

    for (int64_t ep = 1; ep <= epochs; ++ep) {
        reweight_epoch(g, ep, rng, stats);
        rebuild_subgraph_epoch(g, ep, rng, stats);
        int64_t ep_hash = compute_mst(g, stats);
        chk = mix_hash(chk, ep_hash);
        chk = mix_hash(chk, stats.last_mst_cost);
    }

    int64_t live_directed_edges = verify_graph_symmetry(g);
    chk = mix_hash(chk, live_directed_edges);
    chk = mix_hash(chk, stats.edges_created);
    chk = mix_hash(chk, stats.edges_removed);
    chk = mix_hash(chk, stats.edges_reweighted);
    chk = mix_hash(chk, stats.verts_rebuilt);
    chk = mix_hash(chk, stats.hash_hits);
    chk = mix_hash(chk, stats.hash_misses);
    chk = mix_hash(chk, stats.relax_updates);
    chk = mix_hash(chk, stats.mst_edges_total);
    chk = mix_hash(chk, stats.last_mst_cost);
    int64_t t2 = now_ns();

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_graph(g);
    g.reset();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << live_directed_edges << " "
                  << stats.edges_created << " "
                  << stats.edges_removed << " "
                  << stats.edges_reweighted << " "
                  << stats.verts_rebuilt << " "
                  << stats.hash_hits << " "
                  << stats.hash_misses << " "
                  << stats.relax_updates << " "
                  << stats.mst_edges_total << " "
                  << stats.last_mst_cost << "\n";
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
    int64_t num_verts = clamp_int(arg_or_default(argc, argv, 3, 256), 8, 4096);
    int64_t avg_degree = clamp_int(arg_or_default(argc, argv, 4, 64), 2, num_verts - 1);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 5, 6), 1, 50);
    int64_t seed = arg_or_default(argc, argv, 6, 19950302);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(num_verts, avg_degree, epochs, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in jolden_mst");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(num_verts, avg_degree, epochs, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in jolden_mst");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << num_verts << " " << avg_degree << " "
              << epochs << " " << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
