// Unseen External Benchmark (Phase 7D Stratum 2-A, C++17 Reference): Dynamic SCC Backbone Graph
//
// Bit-for-bit parity counterpart to `dynamic_scc_backbone.tq`.
// Uses `std::shared_ptr` across all cyclic directed graph links
// (`GraphVertex.{out_edges,in_edges}`, `DirEdge.{src,dst}`) with explicit
// manual cycle breaking on evicted dynamic cohorts and final teardown so zero
// memory leaks occur.
//
// External provenance:
//   - Robert E. Tarjan, "Depth-First Search and Linear Graph Algorithms,"
//     SIAM Journal on Computing, 1(2):146-160, June 1972.
//     DOI: 10.1137/0201010.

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

int64_t min_int(int64_t a, int64_t b) {
    return (a < b) ? a : b;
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

struct GraphVertex;

struct DirEdge {
    int64_t id;
    std::shared_ptr<GraphVertex> src;
    std::shared_ptr<GraphVertex> dst;
    bool alive = true;
    int64_t epoch_added;

    DirEdge(int64_t id_, std::shared_ptr<GraphVertex> s_, std::shared_ptr<GraphVertex> d_, int64_t ep_)
        : id(id_), src(std::move(s_)), dst(std::move(d_)), epoch_added(ep_) {}
};

struct GraphVertex {
    int64_t id;
    int64_t cluster;
    bool is_backbone;
    int64_t born_epoch;
    bool alive = true;
    std::vector<std::shared_ptr<DirEdge>> out_edges;
    std::vector<std::shared_ptr<DirEdge>> in_edges;
    int64_t t_index = -1;
    int64_t t_low = -1;
    bool on_stack = false;
    int64_t scc_id = -1;
    int64_t visit_stamp = 0;

    GraphVertex(int64_t id_, int64_t cl_, bool bb_, int64_t ep_)
        : id(id_), cluster(cl_), is_backbone(bb_), born_epoch(ep_) {}
};

struct SccStats {
    int64_t next_vid = 1;
    int64_t next_eid = 1;
    int64_t edges_added = 0;
    int64_t edges_rewired = 0;
    int64_t nodes_created = 0;
    int64_t nodes_evicted = 0;
    int64_t scc_runs = 0;
    int64_t last_scc_count = 0;
    int64_t last_max_scc = 0;
    int64_t bfs_visited = 0;
    int64_t visit_stamp = 1;
};

bool has_edge(const std::shared_ptr<GraphVertex>& src, const std::shared_ptr<GraphVertex>& dst) {
    for (const auto& e : src->out_edges) {
        if (e->alive && e->dst == dst) return true;
    }
    return false;
}

bool add_edge(
    const std::shared_ptr<GraphVertex>& src,
    const std::shared_ptr<GraphVertex>& dst,
    int64_t epoch,
    SccStats& stats
) {
    if (src == dst || !src->alive || !dst->alive) return false;
    if (has_edge(src, dst)) return false;
    int64_t eid = stats.next_eid++;
    auto e = std::make_shared<DirEdge>(eid, src, dst, epoch);
    src->out_edges.push_back(e);
    dst->in_edges.push_back(e);
    stats.edges_added++;
    return true;
}

void remove_out_edge_ref(const std::shared_ptr<GraphVertex>& src, const std::shared_ptr<DirEdge>& target) {
    std::vector<std::shared_ptr<DirEdge>> next_out;
    next_out.reserve(src->out_edges.size());
    for (const auto& e : src->out_edges) {
        if (e != target) next_out.push_back(e);
    }
    src->out_edges = std::move(next_out);
}

void remove_in_edge_ref(const std::shared_ptr<GraphVertex>& dst, const std::shared_ptr<DirEdge>& target) {
    std::vector<std::shared_ptr<DirEdge>> next_in;
    next_in.reserve(dst->in_edges.size());
    for (const auto& e : dst->in_edges) {
        if (e != target) next_in.push_back(e);
    }
    dst->in_edges = std::move(next_in);
}

void compact_survivor_vertex(const std::shared_ptr<GraphVertex>& v) {
    std::vector<std::shared_ptr<DirEdge>> new_out;
    new_out.reserve(v->out_edges.size());
    for (const auto& e : v->out_edges) {
        if (e->alive && e->dst->alive) new_out.push_back(e);
    }
    v->out_edges = std::move(new_out);

    std::vector<std::shared_ptr<DirEdge>> new_in;
    new_in.reserve(v->in_edges.size());
    for (const auto& e : v->in_edges) {
        if (e->alive && e->src->alive) new_in.push_back(e);
    }
    v->in_edges = std::move(new_in);
}

void teardown_vertices(std::vector<std::shared_ptr<GraphVertex>>& verts) {
    for (auto& v : verts) {
        for (auto& e : v->out_edges) {
            e->src.reset();
            e->dst.reset();
        }
        for (auto& e : v->in_edges) {
            e->src.reset();
            e->dst.reset();
        }
        v->out_edges.clear();
        v->in_edges.clear();
    }
    verts.clear();
}

void build_backbone(
    int64_t backbone_nodes,
    int64_t num_clusters,
    std::vector<std::shared_ptr<GraphVertex>>& live_nodes,
    LehmerRng& rng,
    SccStats& stats
) {
    int64_t core_count = (backbone_nodes * 85) / 100;
    if (core_count < num_clusters) core_count = backbone_nodes;
    live_nodes.reserve(static_cast<size_t>(backbone_nodes));
    for (int64_t i = 0; i < backbone_nodes; ++i) {
        int64_t vid = stats.next_vid++;
        int64_t cid = i % num_clusters;
        bool is_core = (i < core_count);
        live_nodes.push_back(std::make_shared<GraphVertex>(vid, cid, is_core, 0));
        stats.nodes_created++;
    }

    auto dummy = live_nodes[0];
    std::vector<std::shared_ptr<GraphVertex>> cluster_heads(static_cast<size_t>(num_clusters), dummy);
    std::vector<std::shared_ptr<GraphVertex>> cluster_tails(static_cast<size_t>(num_clusters), dummy);
    std::vector<bool> cluster_has(static_cast<size_t>(num_clusters), false);

    for (const auto& u : live_nodes) {
        size_t c = static_cast<size_t>(u->cluster);
        if (!cluster_has[c]) {
            cluster_heads[c] = u;
            cluster_tails[c] = u;
            cluster_has[c] = true;
        } else {
            add_edge(cluster_tails[c], u, 0, stats);
            cluster_tails[c] = u;
        }
    }
    for (int64_t c = 0; c < num_clusters; ++c) {
        size_t cu = static_cast<size_t>(c);
        if (cluster_has[cu] && cluster_tails[cu] != cluster_heads[cu]) {
            add_edge(cluster_tails[cu], cluster_heads[cu], 0, stats);
        }
    }

    int64_t n = static_cast<int64_t>(live_nodes.size());
    for (int64_t i = 0; i < n; ++i) {
        const auto& u = live_nodes[static_cast<size_t>(i)];
        int64_t step1 = 1 + rng.next_mod(n - 1);
        const auto& v1 = live_nodes[static_cast<size_t>((i + step1) % n)];
        if (v1->cluster == u->cluster) {
            add_edge(u, v1, 0, stats);
        } else {
            const auto& alt = live_nodes[static_cast<size_t>((i + num_clusters) % n)];
            add_edge(u, alt, 0, stats);
        }
        if ((i % 4) == 0) {
            const auto& back = live_nodes[static_cast<size_t>((i + n - num_clusters) % n)];
            add_edge(u, back, 0, stats);
        }
    }
    for (int64_t c = 0; c < num_clusters; ++c) {
        size_t cu = static_cast<size_t>(c);
        size_t next_cu = static_cast<size_t>((c + 1) % num_clusters);
        if (cluster_has[cu] && cluster_has[next_cu]) {
            add_edge(cluster_tails[cu], cluster_heads[next_cu], 0, stats);
        }
    }
}

void rewire_edges(
    const std::vector<std::shared_ptr<GraphVertex>>& live_nodes,
    int64_t rewires,
    int64_t epoch,
    LehmerRng& rng,
    SccStats& stats
) {
    int64_t n = static_cast<int64_t>(live_nodes.size());
    if (n < 3) return;
    for (int64_t r = 0; r < rewires; ++r) {
        const auto& u = live_nodes[static_cast<size_t>(rng.next_mod(n))];
        if (u->out_edges.size() <= 1) continue;
        int64_t ei = rng.next_mod(static_cast<int64_t>(u->out_edges.size()));
        auto old_e = u->out_edges[static_cast<size_t>(ei)];
        if (u->is_backbone && old_e->dst->is_backbone && old_e->epoch_added == 0 && ei == 0) {
            continue;
        }
        const auto& dst_new = live_nodes[static_cast<size_t>(rng.next_mod(n))];
        if (dst_new == u || dst_new == old_e->dst || has_edge(u, dst_new)) {
            continue;
        }
        auto old_dst = old_e->dst;
        old_e->alive = false;
        remove_out_edge_ref(u, old_e);
        remove_in_edge_ref(old_dst, old_e);
        add_edge(u, dst_new, epoch, stats);
        stats.edges_rewired++;
    }
}

std::vector<std::shared_ptr<GraphVertex>> churn_dynamic_cohort(
    std::vector<std::shared_ptr<GraphVertex>>& live_nodes,
    int64_t num_clusters,
    int64_t churn_count,
    int64_t epoch,
    LehmerRng& rng,
    SccStats& stats
) {
    if (churn_count <= 0) return std::move(live_nodes);
    std::vector<size_t> dyn_indices;
    for (size_t i = 0; i < live_nodes.size(); ++i) {
        if (!live_nodes[i]->is_backbone) dyn_indices.push_back(i);
    }
    int64_t to_evict = min_int(churn_count, static_cast<int64_t>(dyn_indices.size()));
    int64_t evicted = 0;
    if (to_evict > 0) {
        int64_t dyn_len = static_cast<int64_t>(dyn_indices.size());
        int64_t start_off = rng.next_mod(dyn_len);
        for (int64_t k = 0; k < to_evict; ++k) {
            size_t idx = dyn_indices[static_cast<size_t>((start_off + k) % dyn_len)];
            auto& victim = live_nodes[idx];
            if (victim->alive) {
                victim->alive = false;
                evicted++;
                stats.nodes_evicted++;
            }
        }
    }

    std::vector<std::shared_ptr<GraphVertex>> survivors;
    std::vector<std::shared_ptr<GraphVertex>> dead_nodes;
    survivors.reserve(live_nodes.size());
    for (auto& v : live_nodes) {
        if (v->alive) {
            compact_survivor_vertex(v);
            survivors.push_back(std::move(v));
        } else {
            dead_nodes.push_back(std::move(v));
        }
    }
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_vertices(dead_nodes);

    std::shared_ptr<GraphVertex> prev_dyn;
    int64_t n_surv = static_cast<int64_t>(survivors.size());
    for (int64_t k = 0; k < evicted; ++k) {
        int64_t vid = stats.next_vid++;
        int64_t cid = rng.next_mod(num_clusters);
        auto node = std::make_shared<GraphVertex>(vid, cid, false, epoch);
        stats.nodes_created++;
        if (n_surv > 0) {
            auto p1 = survivors[static_cast<size_t>(rng.next_mod(n_surv))];
            auto p2 = survivors[static_cast<size_t>(rng.next_mod(n_surv))];
            add_edge(node, p1, epoch, stats);
            add_edge(p2, node, epoch, stats);
        }
        if (prev_dyn) {
            add_edge(prev_dyn, node, epoch, stats);
            if (rng.next_mod(100) < 50) {
                add_edge(node, prev_dyn, epoch, stats);
            }
        }
        prev_dyn = node;
        survivors.push_back(std::move(node));
    }
    return survivors;
}

int64_t run_tarjan_scc_fast(const std::vector<std::shared_ptr<GraphVertex>>& live_nodes, SccStats& stats) {
    for (const auto& v : live_nodes) {
        v->t_index = -1;
        v->t_low = -1;
        v->on_stack = false;
        v->scc_id = -1;
    }

    int64_t next_idx = 0;
    int64_t scc_count = 0;
    int64_t max_scc = 0;
    std::vector<std::shared_ptr<GraphVertex>> t_stack;
    size_t tsp = 0;
    std::vector<std::shared_ptr<GraphVertex>> call_v;
    std::vector<size_t> call_ei;
    size_t csp = 0;

    for (const auto& root : live_nodes) {
        if (root->t_index >= 0) continue;
        root->t_index = next_idx;
        root->t_low = next_idx;
        next_idx++;
        root->on_stack = true;
        if (tsp < t_stack.size()) t_stack[tsp] = root;
        else t_stack.push_back(root);
        tsp++;
        if (csp < call_v.size()) {
            call_v[csp] = root;
            call_ei[csp] = 0;
        } else {
            call_v.push_back(root);
            call_ei.push_back(0);
        }
        csp++;

        while (csp > 0) {
            size_t top = csp - 1;
            auto u = call_v[top];
            size_t ei = call_ei[top];
            if (ei < u->out_edges.size()) {
                call_ei[top] = ei + 1;
                auto w = u->out_edges[ei]->dst;
                if (w->t_index < 0) {
                    w->t_index = next_idx;
                    w->t_low = next_idx;
                    next_idx++;
                    w->on_stack = true;
                    if (tsp < t_stack.size()) t_stack[tsp] = w;
                    else t_stack.push_back(w);
                    tsp++;
                    if (csp < call_v.size()) {
                        call_v[csp] = w;
                        call_ei[csp] = 0;
                    } else {
                        call_v.push_back(w);
                        call_ei.push_back(0);
                    }
                    csp++;
                } else if (w->on_stack) {
                    u->t_low = min_int(u->t_low, w->t_index);
                }
            } else {
                if (u->t_low == u->t_index) {
                    int64_t scc_sz = 0;
                    while (tsp > 0) {
                        tsp--;
                        auto z = t_stack[tsp];
                        z->on_stack = false;
                        z->scc_id = scc_count;
                        scc_sz++;
                        if (z == u) break;
                    }
                    if (scc_sz > max_scc) max_scc = scc_sz;
                    scc_count++;
                }
                csp--;
                if (csp > 0) {
                    auto parent_v = call_v[csp - 1];
                    parent_v->t_low = min_int(parent_v->t_low, u->t_low);
                }
            }
        }
    }

    stats.scc_runs++;
    stats.last_scc_count = scc_count;
    stats.last_max_scc = max_scc;
    return scc_count;
}

int64_t run_bfs_query(
    const std::shared_ptr<GraphVertex>& src,
    int64_t target_id,
    int64_t limit,
    SccStats& stats
) {
    int64_t stamp = ++stats.visit_stamp;
    src->visit_stamp = stamp;
    std::vector<std::shared_ptr<GraphVertex>> queue;
    queue.push_back(src);
    size_t qi = 0;
    int64_t seen = 0;
    int64_t found = 0;

    while (qi < queue.size() && seen < limit) {
        auto u = queue[qi++];
        seen++;
        if (u->id == target_id) {
            found = 1;
            break;
        }
        for (const auto& e : u->out_edges) {
            const auto& w = e->dst;
            if (w->visit_stamp != stamp) {
                w->visit_stamp = stamp;
                queue.push_back(w);
            }
        }
    }
    stats.bfs_visited += seen;
    return found * 10000 + seen;
}

int64_t verify_graph(const std::vector<std::shared_ptr<GraphVertex>>& live_nodes, int64_t out_counts[3]) {
    int64_t out_total = 0;
    int64_t in_total = 0;
    int64_t backbone_alive = 0;
    int64_t h = 109;
    for (const auto& v : live_nodes) {
        if (!v->alive) giveup("Dead vertex in live_nodes in dynamic_scc_backbone");
        if (v->is_backbone) backbone_alive++;
        if (v->scc_id < 0) giveup("Vertex missing SCC id in dynamic_scc_backbone");
        for (const auto& e : v->out_edges) {
            if (!e->alive || e->src != v || !e->dst->alive) {
                giveup("Corrupt out_edge in dynamic_scc_backbone");
            }
            out_total++;
        }
        for (const auto& e : v->in_edges) {
            if (!e->alive || e->dst != v || !e->src->alive) {
                giveup("Corrupt in_edge in dynamic_scc_backbone");
            }
            in_total++;
        }
        h = mix_hash(h, v->id);
        h = mix_hash(h, v->scc_id);
        h = mix_hash(h, static_cast<int64_t>(v->out_edges.size()));
    }
    if (out_total != in_total) {
        giveup("Edge conservation violated in dynamic_scc_backbone");
    }
    out_counts[0] = static_cast<int64_t>(live_nodes.size());
    out_counts[1] = out_total;
    out_counts[2] = backbone_alive;
    return h;
}

int64_t run_once(
    int64_t backbone_nodes,
    int64_t num_clusters,
    int64_t epochs,
    int64_t rewires_per_epoch,
    int64_t churn_nodes_per_epoch,
    int64_t bfs_queries_per_epoch,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    SccStats stats;
    std::vector<std::shared_ptr<GraphVertex>> live_nodes;
    build_backbone(backbone_nodes, num_clusters, live_nodes, rng, stats);
    int64_t t1 = now_ns();

    int64_t chk = 89;
    int64_t bfs_limit = backbone_nodes / 2;
    if (bfs_limit < 8) bfs_limit = 8;

    for (int64_t ep = 1; ep <= epochs; ++ep) {
        rewire_edges(live_nodes, rewires_per_epoch, ep, rng, stats);
        live_nodes = churn_dynamic_cohort(live_nodes, num_clusters, churn_nodes_per_epoch, ep, rng, stats);
        int64_t scc_cnt = run_tarjan_scc_fast(live_nodes, stats);
        chk = mix_hash(chk, scc_cnt);
        chk = mix_hash(chk, stats.last_max_scc);

        int64_t n_live = static_cast<int64_t>(live_nodes.size());
        for (int64_t q = 0; q < bfs_queries_per_epoch; ++q) {
            const auto& s = live_nodes[static_cast<size_t>(rng.next_mod(n_live))];
            const auto& t = live_nodes[static_cast<size_t>(rng.next_mod(n_live))];
            int64_t res = run_bfs_query(s, t->id, bfs_limit, stats);
            chk = mix_hash(chk, res);
        }
    }

    int64_t counts[3] = {0, 0, 0};
    int64_t g_hash = verify_graph(live_nodes, counts);
    chk = mix_hash(chk, g_hash);
    chk = mix_hash(chk, counts[0]);
    chk = mix_hash(chk, counts[1]);
    chk = mix_hash(chk, counts[2]);
    chk = mix_hash(chk, stats.edges_added);
    chk = mix_hash(chk, stats.edges_rewired);
    chk = mix_hash(chk, stats.nodes_evicted);
    chk = mix_hash(chk, stats.last_scc_count);
    chk = mix_hash(chk, stats.last_max_scc);
    chk = mix_hash(chk, stats.bfs_visited);
    int64_t t2 = now_ns();

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_vertices(live_nodes);
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << counts[0] << " "
                  << counts[1] << " "
                  << counts[2] << " "
                  << stats.nodes_created << " "
                  << stats.nodes_evicted << " "
                  << stats.edges_added << " "
                  << stats.edges_rewired << " "
                  << stats.scc_runs << " "
                  << stats.last_scc_count << " "
                  << stats.last_max_scc << " "
                  << stats.bfs_visited << "\n";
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
    int64_t backbone_nodes = clamp_int(arg_or_default(argc, argv, 3, 1024), 8, 50000);
    int64_t num_clusters = clamp_int(arg_or_default(argc, argv, 4, 16), 2, 256);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 5, 32), 1, 200);
    int64_t rewires_per_epoch = clamp_int(arg_or_default(argc, argv, 6, 48), 0, 10000);
    int64_t churn_nodes_per_epoch = clamp_int(arg_or_default(argc, argv, 7, 8), 0, 10000);
    int64_t bfs_queries_per_epoch = clamp_int(arg_or_default(argc, argv, 8, 8), 1, 1000);
    int64_t seed = arg_or_default(argc, argv, 9, 19720601);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(
            backbone_nodes, num_clusters, epochs, rewires_per_epoch,
            churn_nodes_per_epoch, bfs_queries_per_epoch, seed, false
        );
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in dynamic_scc_backbone");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(
            backbone_nodes, num_clusters, epochs, rewires_per_epoch,
            churn_nodes_per_epoch, bfs_queries_per_epoch, seed, true
        );
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in dynamic_scc_backbone");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << backbone_nodes << " " << num_clusters << " "
              << epochs << " " << rewires_per_epoch << " " << churn_nodes_per_epoch << " "
              << bfs_queries_per_epoch << " " << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
