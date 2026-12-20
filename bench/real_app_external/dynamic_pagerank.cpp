// External Benchmark (Group B.3, C++17 Reference): Dynamic Preferential-Attachment PageRank
//
// Bit-for-bit parity counterpart to `dynamic_pagerank.tq`.
// Uses `std::shared_ptr` across all cyclic directed graph links
// (`PageNode.{in_edges,out_edges}`, `LinkEdge.{src,dst,rev_edge}`) with
// explicit manual cycle breaking on evicted subgraphs and final drop.
//
// Build:
//   G:\Programs\LLVM\bin\clang++.exe -O2 -flto -fuse-ld=lld -std=c++17 -Wall -Wextra -Werror dynamic_pagerank.cpp -o dynamic_pagerank_cpp.exe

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
constexpr int64_t NUM_COMMUNITIES = 8;
constexpr int64_t EDGES_PER_NODE = 4;
constexpr int64_t TOTAL_RANK = 1000000000000LL;
constexpr int64_t DAMP_NUM = 85;
constexpr int64_t TELEPORT_NUM = 15;
constexpr int64_t DAMP_DEN = 100;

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

int64_t abs_int(int64_t v) {
    return (v < 0) ? -v : v;
}

struct LehmerRng {
    int64_t seed;

    explicit LehmerRng(int64_t s_) {
        int64_t s = s_ % PM_IM;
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

struct PageNode;

struct LinkEdge {
    int64_t id;
    std::shared_ptr<PageNode> src;
    std::shared_ptr<PageNode> dst;
    int64_t weight;
    bool alive = true;
    std::shared_ptr<LinkEdge> rev_edge;

    LinkEdge(int64_t id_, std::shared_ptr<PageNode> s_, std::shared_ptr<PageNode> d_, int64_t w_)
        : id(id_), src(std::move(s_)), dst(std::move(d_)), weight(w_) {}
};

struct PageNode {
    int64_t id;
    int64_t community;
    int64_t born_epoch;
    bool alive = true;
    int64_t rank;
    int64_t next_rank = 0;
    int64_t out_weight_sum = 0;
    std::vector<std::shared_ptr<LinkEdge>> in_edges;
    std::vector<std::shared_ptr<LinkEdge>> out_edges;

    PageNode(int64_t id_, int64_t comm_, int64_t born_, int64_t init_rank_)
        : id(id_), community(comm_), born_epoch(born_), rank(init_rank_) {}
};

struct GraphStats {
    int64_t next_node_id = 1;
    int64_t next_edge_id = 1;
    int64_t nodes_created = 0;
    int64_t nodes_evicted = 0;
    int64_t edges_created = 0;
    int64_t edges_reciprocal = 0;
    int64_t edges_cut = 0;
    int64_t pr_sweeps = 0;
    int64_t last_l1_residual = 0;
    int64_t top_node_id = 0;
    int64_t top_node_rank = 0;
};

std::shared_ptr<LinkEdge> find_edge(const std::shared_ptr<PageNode>& src, const std::shared_ptr<PageNode>& dst) {
    for (const auto& e : src->out_edges) {
        if (e->alive && e->dst == dst) return e;
    }
    return nullptr;
}

std::shared_ptr<LinkEdge> add_directed_edge(
    const std::shared_ptr<PageNode>& src,
    const std::shared_ptr<PageNode>& dst,
    int64_t weight,
    std::vector<std::shared_ptr<PageNode>>& wheel,
    GraphStats& stats
) {
    if (src == dst || !src->alive || !dst->alive) return nullptr;
    if (find_edge(src, dst)) return nullptr;

    int64_t eid = stats.next_edge_id++;
    auto edge = std::make_shared<LinkEdge>(eid, src, dst, weight);
    src->out_edges.push_back(edge);
    dst->in_edges.push_back(edge);
    src->out_weight_sum += weight;
    stats.edges_created++;

    auto rev = find_edge(dst, src);
    if (rev) {
        edge->rev_edge = rev;
        rev->rev_edge = edge;
        stats.edges_reciprocal++;
    }

    wheel.push_back(dst);
    wheel.push_back(src);
    return edge;
}

void attach_new_node(
    const std::shared_ptr<PageNode>& node,
    const std::vector<std::shared_ptr<PageNode>>& live_nodes,
    std::vector<std::shared_ptr<PageNode>>& wheel,
    LehmerRng& rng,
    GraphStats& stats
) {
    int64_t n_live = static_cast<int64_t>(live_nodes.size());
    if (n_live == 0) return;

    int64_t target_k = EDGES_PER_NODE;
    int64_t added = 0;
    int64_t attempts = 0;
    int64_t max_attempts = EDGES_PER_NODE * 6;

    while (added < target_k && attempts < max_attempts) {
        attempts++;
        bool use_wheel = (!wheel.empty()) && (rng.next_mod(100) < 70);
        std::shared_ptr<PageNode> cand;
        if (use_wheel) {
            cand = wheel[static_cast<size_t>(rng.next_mod(static_cast<int64_t>(wheel.size())))];
        } else {
            cand = live_nodes[static_cast<size_t>(rng.next_mod(n_live))];
        }
        if (!cand->alive || cand == node) continue;
        if (cand->community != node->community && rng.next_mod(100) >= 35) continue;

        int64_t w = 1 + rng.next_mod(4);
        if (add_directed_edge(node, cand, w, wheel, stats)) {
            added++;
            if (rng.next_mod(100) < 30) {
                int64_t rw = 1 + rng.next_mod(4);
                add_directed_edge(cand, node, rw, wheel, stats);
            }
        }
    }

    if (added == 0) {
        auto pick = live_nodes[static_cast<size_t>(rng.next_mod(n_live))];
        add_directed_edge(node, pick, 1, wheel, stats);
    }
}

void build_initial_graph(
    int64_t init_nodes,
    std::vector<std::shared_ptr<PageNode>>& live_nodes,
    std::vector<std::shared_ptr<PageNode>>& wheel,
    LehmerRng& rng,
    GraphStats& stats
) {
    int64_t init_rank = TOTAL_RANK / init_nodes;
    live_nodes.reserve(static_cast<size_t>(init_nodes));
    for (int64_t i = 0; i < init_nodes; ++i) {
        int64_t nid = stats.next_node_id++;
        int64_t comm = i % NUM_COMMUNITIES;
        auto node = std::make_shared<PageNode>(nid, comm, 0, init_rank);
        stats.nodes_created++;
        attach_new_node(node, live_nodes, wheel, rng, stats);
        live_nodes.push_back(node);
        wheel.push_back(node);
    }

    std::vector<std::shared_ptr<PageNode>> comm_heads(NUM_COMMUNITIES);
    std::vector<std::shared_ptr<PageNode>> comm_tails(NUM_COMMUNITIES);
    std::vector<bool> comm_has(NUM_COMMUNITIES, false);
    for (const auto& u : live_nodes) {
        size_t c = static_cast<size_t>(u->community);
        if (!comm_has[c]) {
            comm_heads[c] = u;
            comm_tails[c] = u;
            comm_has[c] = true;
        } else {
            add_directed_edge(comm_tails[c], u, 1 + (u->id & 3), wheel, stats);
            comm_tails[c] = u;
        }
    }
    for (size_t c = 0; c < NUM_COMMUNITIES; ++c) {
        if (comm_has[c] && comm_tails[c] != comm_heads[c]) {
            add_directed_edge(comm_tails[c], comm_heads[c], 2, wheel, stats);
        }
    }
}

void compact_survivor_edges(const std::shared_ptr<PageNode>& node, GraphStats& stats) {
    std::vector<std::shared_ptr<LinkEdge>> new_out;
    new_out.reserve(node->out_edges.size());
    int64_t new_wsum = 0;
    for (auto& e : node->out_edges) {
        if (e->alive && e->dst->alive) {
            new_out.push_back(e);
            new_wsum += e->weight;
        } else {
            if (e->alive) {
                e->alive = false;
                stats.edges_cut++;
            }
            if (e->rev_edge && (!e->rev_edge->src->alive || !e->rev_edge->dst->alive)) {
                e->rev_edge.reset();
            }
        }
    }
    node->out_edges = std::move(new_out);
    node->out_weight_sum = new_wsum;

    std::vector<std::shared_ptr<LinkEdge>> new_in;
    new_in.reserve(node->in_edges.size());
    for (auto& e : node->in_edges) {
        if (e->alive && e->src->alive) {
            new_in.push_back(e);
        } else {
            if (e->alive) {
                e->alive = false;
                stats.edges_cut++;
            }
            if (e->rev_edge && (!e->rev_edge->src->alive || !e->rev_edge->dst->alive)) {
                e->rev_edge.reset();
            }
        }
    }
    node->in_edges = std::move(new_in);
}

void teardown_nodes(std::vector<std::shared_ptr<PageNode>>& nodes) {
    for (auto& u : nodes) {
        for (auto& e : u->out_edges) {
            e->rev_edge.reset();
            e->src.reset();
            e->dst.reset();
        }
        for (auto& e : u->in_edges) {
            e->rev_edge.reset();
            e->src.reset();
            e->dst.reset();
        }
        u->out_edges.clear();
        u->in_edges.clear();
    }
    nodes.clear();
}

std::vector<std::shared_ptr<PageNode>> evict_community_cohort(
    int64_t target_comm,
    int64_t evict_target,
    std::vector<std::shared_ptr<PageNode>>& live_nodes,
    GraphStats& stats
) {
    int64_t n_live = static_cast<int64_t>(live_nodes.size());
    int64_t cap = n_live - 16;
    if (cap <= 0 || evict_target <= 0) return std::move(live_nodes);
    int64_t to_evict = (evict_target > cap) ? cap : evict_target;

    int64_t evicted = 0;
    for (int64_t off = 0; off < NUM_COMMUNITIES && evicted < to_evict; ++off) {
        int64_t comm = (target_comm + off) % NUM_COMMUNITIES;
        for (int64_t i = 0; i < n_live && evicted < to_evict; ++i) {
            auto& u = live_nodes[static_cast<size_t>(i)];
            if (u->alive && u->community == comm) {
                u->alive = false;
                evicted++;
                stats.nodes_evicted++;
            }
        }
    }

    std::vector<std::shared_ptr<PageNode>> survivors;
    std::vector<std::shared_ptr<PageNode>> dead_nodes;
    survivors.reserve(static_cast<size_t>(n_live - evicted));
    dead_nodes.reserve(static_cast<size_t>(evicted));
    for (auto& u : live_nodes) {
        if (u->alive) {
            compact_survivor_edges(u, stats);
            survivors.push_back(std::move(u));
        } else {
            dead_nodes.push_back(std::move(u));
        }
    }
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_nodes(dead_nodes);
    return survivors;
}

std::vector<std::shared_ptr<PageNode>> rebuild_wheel(const std::vector<std::shared_ptr<PageNode>>& live_nodes) {
    std::vector<std::shared_ptr<PageNode>> wheel;
    wheel.reserve(live_nodes.size() * 4);
    for (const auto& u : live_nodes) {
        wheel.push_back(u);
        size_t reps = u->in_edges.size();
        if (reps > 6) reps = 6;
        for (size_t r = 0; r < reps; ++r) {
            wheel.push_back(u);
        }
    }
    return wheel;
}

void run_pagerank_iters(const std::vector<std::shared_ptr<PageNode>>& live_nodes, int64_t pr_iters, GraphStats& stats) {
    int64_t n_live = static_cast<int64_t>(live_nodes.size());
    if (n_live == 0) return;

    int64_t mass_sum = 0;
    for (const auto& u : live_nodes) mass_sum += u->rank;
    if (mass_sum <= 0) {
        int64_t eq = TOTAL_RANK / n_live;
        for (const auto& u : live_nodes) u->rank = eq;
    }

    int64_t last_l1 = 0;
    for (int64_t it = 0; it < pr_iters; ++it) {
        int64_t dangling = 0;
        for (const auto& u : live_nodes) {
            u->next_rank = 0;
            if (u->out_weight_sum == 0) dangling += u->rank;
        }
        int64_t base_share = (TOTAL_RANK * TELEPORT_NUM) / (DAMP_DEN * n_live)
            + (dangling * DAMP_NUM) / (DAMP_DEN * n_live);
        for (const auto& u : live_nodes) u->next_rank += base_share;

        for (const auto& u : live_nodes) {
            int64_t wsum = u->out_weight_sum;
            if (wsum > 0) {
                int64_t numer_base = u->rank * DAMP_NUM;
                int64_t denom = DAMP_DEN * wsum;
                for (const auto& e : u->out_edges) {
                    int64_t contrib = (numer_base * e->weight) / denom;
                    e->dst->next_rank += contrib;
                }
            }
        }

        int64_t l1 = 0;
        for (const auto& u : live_nodes) {
            l1 += abs_int(u->next_rank - u->rank);
            u->rank = u->next_rank;
        }
        last_l1 = l1;
        stats.pr_sweeps++;
    }
    stats.last_l1_residual = last_l1;
}

int64_t verify_and_hash_graph(
    const std::vector<std::shared_ptr<PageNode>>& live_nodes,
    GraphStats& stats,
    int64_t out_counts[3]
) {
    int64_t n_live = static_cast<int64_t>(live_nodes.size());
    int64_t out_total = 0;
    int64_t in_total = 0;
    int64_t mass_total = 0;
    int64_t top_id = 0;
    int64_t top_rank = -1;
    int64_t chk = 101;

    for (const auto& u : live_nodes) {
        if (!u->alive) giveup("Dead node found in live_nodes in dynamic_pagerank");
        int64_t wsum = 0;
        for (const auto& e : u->out_edges) {
            if (!e->alive || e->src != u || !e->dst->alive) {
                giveup("Corrupt outgoing edge invariant in dynamic_pagerank");
            }
            wsum += e->weight;
            out_total++;
        }
        if (wsum != u->out_weight_sum) giveup("out_weight_sum mismatch in dynamic_pagerank");
        for (const auto& e : u->in_edges) {
            if (!e->alive || e->dst != u || !e->src->alive) {
                giveup("Corrupt incoming edge invariant in dynamic_pagerank");
            }
            in_total++;
        }
        mass_total += u->rank;
        if (u->rank > top_rank || (u->rank == top_rank && u->id < top_id)) {
            top_rank = u->rank;
            top_id = u->id;
        }
        chk = mix_hash(chk, u->id);
        chk = mix_hash(chk, u->rank);
        chk = mix_hash(chk, static_cast<int64_t>(u->out_edges.size()));
        chk = mix_hash(chk, static_cast<int64_t>(u->in_edges.size()));
    }

    if (out_total != in_total) {
        giveup("Edge conservation violated (out_total != in_total) in dynamic_pagerank");
    }
    stats.top_node_id = top_id;
    stats.top_node_rank = top_rank;
    out_counts[0] = n_live;
    out_counts[1] = out_total;
    out_counts[2] = mass_total;
    return chk;
}

int64_t run_once(
    int64_t init_nodes,
    int64_t batch_nodes,
    int64_t epochs,
    int64_t evict_pct,
    int64_t pr_iters,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    GraphStats stats;
    std::vector<std::shared_ptr<PageNode>> live_nodes;
    std::vector<std::shared_ptr<PageNode>> wheel;
    build_initial_graph(init_nodes, live_nodes, wheel, rng, stats);
    int64_t t1 = now_ns();

    for (int64_t ep = 1; ep <= epochs; ++ep) {
        int64_t evict_target = (batch_nodes * evict_pct) / 100;
        int64_t target_comm = (ep - 1) % NUM_COMMUNITIES;
        live_nodes = evict_community_cohort(target_comm, evict_target, live_nodes, stats);
        wheel = rebuild_wheel(live_nodes);

        int64_t n_live_before = static_cast<int64_t>(live_nodes.size());
        int64_t init_rank = TOTAL_RANK / n_live_before;
        for (int64_t k = 0; k < batch_nodes; ++k) {
            int64_t nid = stats.next_node_id++;
            int64_t comm = (target_comm + rng.next_mod(NUM_COMMUNITIES)) % NUM_COMMUNITIES;
            auto node = std::make_shared<PageNode>(nid, comm, ep, init_rank);
            stats.nodes_created++;
            attach_new_node(node, live_nodes, wheel, rng, stats);
            live_nodes.push_back(node);
            wheel.push_back(node);
        }

        run_pagerank_iters(live_nodes, pr_iters, stats);
    }

    int64_t counts[3] = {0, 0, 0};
    int64_t chk = verify_and_hash_graph(live_nodes, stats, counts);
    chk = mix_hash(chk, counts[0]);
    chk = mix_hash(chk, counts[1]);
    chk = mix_hash(chk, counts[2]);
    chk = mix_hash(chk, stats.nodes_created);
    chk = mix_hash(chk, stats.nodes_evicted);
    chk = mix_hash(chk, stats.edges_created);
    chk = mix_hash(chk, stats.edges_reciprocal);
    chk = mix_hash(chk, stats.edges_cut);
    chk = mix_hash(chk, stats.pr_sweeps);
    chk = mix_hash(chk, stats.last_l1_residual);
    chk = mix_hash(chk, stats.top_node_id);
    chk = mix_hash(chk, stats.top_node_rank);
    int64_t t2 = now_ns();

    wheel.clear();
    teardown_nodes(live_nodes);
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
                  << stats.nodes_created << " "
                  << stats.nodes_evicted << " "
                  << stats.edges_created << " "
                  << stats.edges_reciprocal << " "
                  << stats.edges_cut << " "
                  << stats.pr_sweeps << " "
                  << stats.last_l1_residual << " "
                  << stats.top_node_id << " "
                  << stats.top_node_rank << "\n";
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
    int64_t init_nodes = clamp_int(arg_or_default(argc, argv, 3, 1200), 32, 50000);
    int64_t batch_nodes = clamp_int(arg_or_default(argc, argv, 4, 250), 0, 20000);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 5, 6), 1, 50);
    int64_t evict_pct = clamp_int(arg_or_default(argc, argv, 6, 60), 0, 100);
    int64_t pr_iters = clamp_int(arg_or_default(argc, argv, 7, 12), 1, 100);
    int64_t seed = arg_or_default(argc, argv, 8, 19991101);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(init_nodes, batch_nodes, epochs, evict_pct, pr_iters, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in dynamic_pagerank");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(init_nodes, batch_nodes, epochs, evict_pct, pr_iters, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in dynamic_pagerank");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << init_nodes << " " << batch_nodes << " "
              << epochs << " " << evict_pct << " " << pr_iters << " " << seed << " "
              << ref_chk << " verified=true\n";
    return 0;
}
