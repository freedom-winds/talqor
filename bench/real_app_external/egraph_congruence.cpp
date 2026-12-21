// Unseen External Benchmark (Phase 7D Stratum 3-A, C++17 Reference): Equality-Saturation E-Graph Congruence Closure
//
// Bit-for-bit parity counterpart to `egraph_congruence.tq`.
// Uses `std::shared_ptr` across all cyclic e-graph links (`EClass.{parent_uf,
// nodes,parents}`, `ENode.{owner,args}`) and transient `LookupHandle` wrappers.
// Weak-pointer teardown registries break all surviving/retired cycles cleanly
// at drop time without altering mid-run reachability or `c.parents` semantics.
//
// External provenance:
//   - Greg Nelson and Derek C. Oppen, "Fast Decision Procedures Based on
//     Congruence Closure," Journal of the ACM, 27(2):356-364, April 1980.
//     DOI: 10.1145/322186.322198.
//   - Max Willsey, Chandrakana Nandi, Yisu Remy Wang, Oliver Flatt,
//     Zachary Tatlock, and Pavel Panchekha, "egg: Fast and Extensible Equality
//     Saturation," Proc. ACM Program. Lang. (POPL '21), 5:23:1-23:29, Jan 2021.
//     DOI: 10.1145/3434304.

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
constexpr int64_t HASH_BUCKETS = 257;
constexpr int64_t OP_CONST = 0;
constexpr int64_t OP_VAR = 1;
constexpr int64_t OP_NEG = 2;
constexpr int64_t OP_ADD = 3;
constexpr int64_t OP_SUB = 4;
constexpr int64_t OP_MUL = 5;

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

struct EClass;

struct ENode {
    int64_t id;
    int64_t op;
    int64_t imm;
    std::vector<std::shared_ptr<EClass>> args;
    std::shared_ptr<EClass> owner;
    int64_t key_hash;

    ENode(int64_t id_, int64_t op_, int64_t imm_, std::vector<std::shared_ptr<EClass>> args_, int64_t kh_)
        : id(id_), op(op_), imm(imm_), args(std::move(args_)), key_hash(kh_) {}
};

struct EClass {
    int64_t id;
    std::shared_ptr<EClass> parent_uf;
    bool alive = true;
    std::vector<std::shared_ptr<ENode>> nodes;
    std::vector<std::shared_ptr<ENode>> parents;
    int64_t best_cost = 1000000;

    explicit EClass(int64_t id_) : id(id_) {}
};

struct LookupHandle {
    std::shared_ptr<EClass> cls;
    std::shared_ptr<ENode> node;
    int64_t key;
    int64_t depth;

    LookupHandle(std::shared_ptr<EClass> c, std::shared_ptr<ENode> n, int64_t k, int64_t d)
        : cls(std::move(c)), node(std::move(n)), key(k), depth(d) {}
};

struct EGraphStats {
    int64_t next_cid = 1;
    int64_t next_nid = 1;
    int64_t nodes_created = 0;
    int64_t nodes_deduped = 0;
    int64_t merges = 0;
    int64_t rebuilds = 0;
    int64_t rewrites_applied = 0;
    int64_t probes_done = 0;
    int64_t probe_hits = 0;
    int64_t probe_acc = 0;
};

inline std::shared_ptr<EClass> req_cls(const std::shared_ptr<EClass>& c) {
    if (!c) giveup("Unexpected null EClass pointer in egraph_congruence");
    return c;
}

std::shared_ptr<EClass> egraph_find(const std::shared_ptr<EClass>& c) {
    auto cur = c;
    while (cur->parent_uf) cur = cur->parent_uf;
    auto root = cur;
    auto p = c;
    while (p != root) {
        auto nxt = req_cls(p->parent_uf);
        p->parent_uf = root;
        p = nxt;
    }
    return root;
}

int64_t compute_key(int64_t op, int64_t imm, int64_t a0, int64_t a1) {
    int64_t h = mix_hash(17, op);
    h = mix_hash(h, imm);
    h = mix_hash(h, a0);
    h = mix_hash(h, a1);
    return h;
}

bool enode_matches_key(
    const std::shared_ptr<ENode>& n,
    int64_t op,
    int64_t imm,
    const std::vector<std::shared_ptr<EClass>>& c_args
) {
    if (n->op != op || n->imm != imm || n->args.size() != c_args.size()) return false;
    for (size_t i = 0; i < c_args.size(); ++i) {
        if (egraph_find(n->args[i]) != c_args[i]) return false;
    }
    return true;
}

int64_t enode_key_from_node(const std::shared_ptr<ENode>& n) {
    int64_t a0 = 0;
    int64_t a1 = 0;
    if (!n->args.empty()) a0 = egraph_find(n->args[0])->id;
    if (n->args.size() > 1) a1 = egraph_find(n->args[1])->id;
    return compute_key(n->op, n->imm, a0, a1);
}

std::vector<std::vector<std::shared_ptr<ENode>>> make_empty_buckets() {
    return std::vector<std::vector<std::shared_ptr<ENode>>>(static_cast<size_t>(HASH_BUCKETS));
}

struct EGraph {
    std::vector<std::shared_ptr<EClass>> classes;
    std::vector<std::vector<std::shared_ptr<ENode>>> buckets;
    std::vector<std::shared_ptr<EClass>> worklist;
    std::vector<std::weak_ptr<EClass>> all_classes_weak;
    std::vector<std::weak_ptr<ENode>> all_nodes_weak;
    EGraphStats& stats;

    explicit EGraph(EGraphStats& st) : buckets(make_empty_buckets()), stats(st) {}

    std::shared_ptr<LookupHandle> probe_bucket(
        int64_t op,
        int64_t imm,
        const std::vector<std::shared_ptr<EClass>>& c_args,
        int64_t key
    ) const {
        size_t bi = static_cast<size_t>(key % HASH_BUCKETS);
        const auto& bucket = buckets[bi];
        for (size_t i = 0; i < bucket.size(); ++i) {
            const auto& n = bucket[i];
            if (n->key_hash == key && enode_matches_key(n, op, imm, c_args)) {
                auto owner = egraph_find(req_cls(n->owner));
                return std::make_shared<LookupHandle>(owner, n, key, static_cast<int64_t>(i + 1));
            }
        }
        return nullptr;
    }

    std::shared_ptr<EClass> add_node(
        int64_t op,
        int64_t imm,
        const std::vector<std::shared_ptr<EClass>>& raw_args
    ) {
        std::vector<std::shared_ptr<EClass>> c_args;
        c_args.reserve(raw_args.size());
        int64_t a0 = 0;
        int64_t a1 = 0;
        for (size_t i = 0; i < raw_args.size(); ++i) {
            auto rc = egraph_find(raw_args[i]);
            c_args.push_back(rc);
            if (i == 0) a0 = rc->id;
            else if (i == 1) a1 = rc->id;
        }
        int64_t key = compute_key(op, imm, a0, a1);
        auto hit = probe_bucket(op, imm, c_args, key);
        if (hit) return hit->cls;

        int64_t cid = stats.next_cid++;
        int64_t nid = stats.next_nid++;
        auto cls = std::make_shared<EClass>(cid);
        auto node = std::make_shared<ENode>(nid, op, imm, c_args, key);
        node->owner = cls;
        cls->nodes.push_back(node);
        for (const auto& ac : c_args) ac->parents.push_back(node);
        size_t bi = static_cast<size_t>(key % HASH_BUCKETS);
        buckets[bi].push_back(node);
        classes.push_back(cls);
        all_classes_weak.push_back(cls);
        all_nodes_weak.push_back(node);
        stats.nodes_created++;
        return cls;
    }

    std::shared_ptr<EClass> merge(const std::shared_ptr<EClass>& a, const std::shared_ptr<EClass>& b) {
        auto ra = egraph_find(a);
        auto rb = egraph_find(b);
        if (ra == rb) return ra;

        auto keep = ra;
        auto drop = rb;
        if (rb->id < ra->id) {
            keep = rb;
            drop = ra;
        }
        drop->parent_uf = keep;
        drop->alive = false;
        for (const auto& n : drop->nodes) keep->nodes.push_back(n);
        for (const auto& pn : drop->parents) keep->parents.push_back(pn);
        worklist.push_back(keep);
        stats.merges++;
        return keep;
    }

    void rebuild() {
        stats.rebuilds++;
        int64_t guard = 0;
        while (!worklist.empty() && guard < 16) {
            guard++;
            auto pending = std::move(worklist);
            worklist.clear();
            auto new_buckets = make_empty_buckets();
            std::vector<std::shared_ptr<EClass>> pending_a;
            std::vector<std::shared_ptr<EClass>> pending_b;

            for (const auto& c : classes) {
                if (!c->alive || egraph_find(c) != c) continue;
                std::vector<std::shared_ptr<ENode>> unique_nodes;
                for (const auto& n : c->nodes) {
                    std::vector<std::shared_ptr<EClass>> canon_args;
                    canon_args.reserve(n->args.size());
                    for (const auto& arg : n->args) canon_args.push_back(egraph_find(arg));
                    n->args = std::move(canon_args);
                    int64_t key = enode_key_from_node(n);
                    n->key_hash = key;
                    size_t bi = static_cast<size_t>(key % HASH_BUCKETS);
                    auto& bucket = new_buckets[bi];
                    std::shared_ptr<ENode> matched;
                    for (const auto& other : bucket) {
                        if (other->key_hash == key && enode_matches_key(other, n->op, n->imm, n->args)) {
                            matched = other;
                            break;
                        }
                    }
                    if (matched) {
                        auto prev_owner = egraph_find(req_cls(matched->owner));
                        if (prev_owner != c) {
                            pending_a.push_back(prev_owner);
                            pending_b.push_back(c);
                        }
                        stats.nodes_deduped++;
                    } else {
                        n->owner = c;
                        bucket.push_back(n);
                        unique_nodes.push_back(n);
                    }
                }
                c->nodes = std::move(unique_nodes);
            }
            buckets = std::move(new_buckets);

            std::vector<std::shared_ptr<EClass>> live_classes;
            for (const auto& c : classes) {
                if (c->alive && egraph_find(c) == c) {
                    std::vector<std::shared_ptr<ENode>> next_parents;
                    for (const auto& pn : c->parents) {
                        if (pn->owner && egraph_find(pn->owner)->alive) {
                            next_parents.push_back(pn);
                        }
                    }
                    c->parents = std::move(next_parents);
                    live_classes.push_back(c);
                }
            }
            classes = std::move(live_classes);

            for (size_t i = 0; i < pending_a.size(); ++i) {
                merge(pending_a[i], pending_b[i]);
            }
            if (pending.empty()) break;
        }
    }

    int64_t compute_costs() {
        size_t n = classes.size();
        for (size_t i = 0; i < n; ++i) classes[i]->best_cost = 1000000;
        for (int64_t pass = 0; pass < 8; ++pass) {
            bool changed = false;
            for (size_t i = 0; i < n; ++i) {
                const auto& c = classes[i];
                for (const auto& node : c->nodes) {
                    int64_t cost = 1;
                    if (node->op == OP_MUL) cost = 3;
                    else if (node->op == OP_ADD || node->op == OP_SUB) cost = 2;
                    for (const auto& arg : node->args) {
                        cost += egraph_find(arg)->best_cost;
                    }
                    if (cost < c->best_cost) {
                        c->best_cost = cost;
                        changed = true;
                    }
                }
            }
            if (!changed) break;
        }
        int64_t sum = 0;
        for (size_t i = 0; i < n; ++i) {
            int64_t bc = classes[i]->best_cost;
            if (bc < 1000000) sum += bc;
        }
        return sum;
    }

    void teardown() {
        classes.clear();
        buckets.clear();
        worklist.clear();
        for (const auto& wc : all_classes_weak) {
            if (auto c = wc.lock()) {
                c->parent_uf.reset();
                c->nodes.clear();
                c->parents.clear();
            }
        }
        for (const auto& wn : all_nodes_weak) {
            if (auto n = wn.lock()) {
                n->owner.reset();
                n->args.clear();
            }
        }
        all_classes_weak.clear();
        all_nodes_weak.clear();
    }
};

int64_t inspect_handle(const std::shared_ptr<LookupHandle>& h) {
    int64_t acc = h->key + h->depth + h->node->op + h->cls->id;
    if (!h->cls->parents.empty()) acc += h->cls->parents[0]->id;
    return acc & MASK30;
}

std::shared_ptr<LookupHandle> build_lookup_handle(
    const std::shared_ptr<EClass>& c,
    const std::shared_ptr<ENode>& n,
    int64_t depth
) {
    int64_t k = enode_key_from_node(n);
    return std::make_shared<LookupHandle>(c, n, k, depth);
}

std::shared_ptr<EClass> build_initial_terms(EGraph& eg, int64_t init_terms, LehmerRng& rng) {
    auto c_zero = eg.add_node(OP_CONST, 0, {});
    (void)eg.add_node(OP_CONST, 1, {});
    for (int64_t v = 0; v < 8; ++v) (void)eg.add_node(OP_VAR, v, {});
    while (static_cast<int64_t>(eg.classes.size()) < init_terms) {
        int64_t pick = rng.next_mod(100);
        int64_t n_cls = static_cast<int64_t>(eg.classes.size());
        auto a = eg.classes[static_cast<size_t>(rng.next_mod(n_cls))];
        auto b = eg.classes[static_cast<size_t>(rng.next_mod(n_cls))];
        if (pick < 30) (void)eg.add_node(OP_ADD, 0, {a, b});
        else if (pick < 55) (void)eg.add_node(OP_MUL, 0, {a, b});
        else if (pick < 75) (void)eg.add_node(OP_SUB, 0, {a, b});
        else if (pick < 90) (void)eg.add_node(OP_NEG, 0, {a});
        else {
            int64_t k = rng.next_mod(4);
            (void)eg.add_node(OP_CONST, k, {});
        }
    }
    return c_zero;
}

void apply_rewrites(EGraph& eg, const std::shared_ptr<EClass>& c_zero, int64_t budget, LehmerRng& rng) {
    int64_t applied = 0;
    int64_t tries = 0;
    int64_t max_tries = budget * 3;
    auto c_one = eg.add_node(OP_CONST, 1, {});
    while (applied < budget && tries < max_tries) {
        tries++;
        int64_t n_cls = static_cast<int64_t>(eg.classes.size());
        if (n_cls == 0) return;
        auto c = eg.classes[static_cast<size_t>(rng.next_mod(n_cls))];
        if (!c->alive || c->nodes.empty()) continue;
        auto node = c->nodes[static_cast<size_t>(rng.next_mod(static_cast<int64_t>(c->nodes.size())))];
        if (node->op == OP_ADD && node->args.size() == 2) {
            auto a = egraph_find(node->args[0]);
            auto b = egraph_find(node->args[1]);
            if (a == egraph_find(c_zero)) {
                eg.merge(c, b);
                applied++;
            } else if (b == egraph_find(c_zero)) {
                eg.merge(c, a);
                applied++;
            } else if ((applied % 3) == 0) {
                auto rev = eg.add_node(OP_ADD, 0, {b, a});
                if (rev != c) {
                    eg.merge(c, rev);
                    applied++;
                }
            }
        } else if (node->op == OP_MUL && node->args.size() == 2) {
            auto a = egraph_find(node->args[0]);
            auto b = egraph_find(node->args[1]);
            if (a == egraph_find(c_one)) {
                eg.merge(c, b);
                applied++;
            } else if (b == egraph_find(c_one)) {
                eg.merge(c, a);
                applied++;
            } else if (a == egraph_find(c_zero) || b == egraph_find(c_zero)) {
                eg.merge(c, c_zero);
                applied++;
            } else {
                auto rev = eg.add_node(OP_MUL, 0, {b, a});
                if (rev != c) {
                    eg.merge(c, rev);
                    applied++;
                }
            }
        } else if (node->op == OP_SUB && node->args.size() == 2) {
            auto a = egraph_find(node->args[0]);
            auto b = egraph_find(node->args[1]);
            if (a == b) {
                eg.merge(c, c_zero);
                applied++;
            }
        } else if (node->op == OP_NEG && node->args.size() == 1) {
            auto inner = egraph_find(node->args[0]);
            for (const auto& in_n : inner->nodes) {
                if (in_n->op == OP_NEG && in_n->args.size() == 1) {
                    eg.merge(c, in_n->args[0]);
                    applied++;
                    break;
                }
            }
        } else {
            auto id_term = eg.add_node(OP_ADD, 0, {c, c_zero});
            eg.merge(c, id_term);
            applied++;
        }
    }
    eg.stats.rewrites_applied += applied;
}

int64_t run_lookup_probes(EGraph& eg, int64_t probes, LehmerRng& rng) {
    int64_t n_cls = static_cast<int64_t>(eg.classes.size());
    if (n_cls == 0) return 0;
    int64_t acc = 19;
    for (int64_t p = 0; p < probes; ++p) {
        const auto& c = eg.classes[static_cast<size_t>(rng.next_mod(n_cls))];
        if (c->nodes.empty()) continue;
        const auto& n = c->nodes[static_cast<size_t>(rng.next_mod(static_cast<int64_t>(c->nodes.size())))];
        auto h = build_lookup_handle(c, n, p & 31);
        acc = mix_hash(acc, inspect_handle(h));
        eg.stats.probes_done++;

        auto hit = eg.probe_bucket(n->op, n->imm, n->args, h->key);
        if (hit) {
            acc = mix_hash(acc, inspect_handle(hit));
            eg.stats.probe_hits++;
        }
        if (!c->parents.empty()) {
            const auto& pn = c->parents[static_cast<size_t>(rng.next_mod(static_cast<int64_t>(c->parents.size())))];
            if (pn->owner) {
                auto po = egraph_find(pn->owner);
                auto ph = build_lookup_handle(po, pn, (p + 1) & 31);
                acc = mix_hash(acc, inspect_handle(ph));
            }
        }
    }
    eg.stats.probe_acc = (eg.stats.probe_acc + acc) & MASK30;
    return acc;
}

int64_t verify_egraph(const EGraph& eg, int64_t out_counts[2]) {
    int64_t live_nodes = 0;
    int64_t bucket_nodes = 0;
    int64_t h = 131;

    for (const auto& c : eg.classes) {
        if (!c->alive || egraph_find(c) != c) {
            giveup("Non-canonical or dead EClass in live classes in egraph_congruence");
        }
        for (const auto& n : c->nodes) {
            if (!n->owner || egraph_find(n->owner) != c) {
                giveup("ENode owner mismatch in egraph_congruence");
            }
            for (const auto& arg : n->args) {
                if (!egraph_find(arg)->alive) {
                    giveup("ENode references dead EClass arg in egraph_congruence");
                }
            }
            live_nodes++;
            h = mix_hash(h, n->op * 64 + n->imm + static_cast<int64_t>(n->args.size()));
        }
        h = mix_hash(h, c->id);
        h = mix_hash(h, static_cast<int64_t>(c->nodes.size()));
    }
    for (const auto& bucket : eg.buckets) bucket_nodes += static_cast<int64_t>(bucket.size());
    if (bucket_nodes != live_nodes) {
        giveup("Hashcons bucket count != live ENode count in egraph_congruence");
    }
    out_counts[0] = static_cast<int64_t>(eg.classes.size());
    out_counts[1] = live_nodes;
    return h;
}

int64_t run_once(
    int64_t init_terms,
    int64_t epochs,
    int64_t rewrites_per_epoch,
    int64_t probes_per_epoch,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    EGraphStats stats;
    EGraph eg(stats);
    auto c_zero = build_initial_terms(eg, init_terms, rng);
    eg.rebuild();
    int64_t t1 = now_ns();

    int64_t chk = 113;
    for (int64_t ep = 0; ep < epochs; ++ep) {
        apply_rewrites(eg, c_zero, rewrites_per_epoch, rng);
        eg.rebuild();
        int64_t p_hash = run_lookup_probes(eg, probes_per_epoch, rng);
        int64_t cost_sum = eg.compute_costs();
        chk = mix_hash(chk, p_hash);
        chk = mix_hash(chk, cost_sum + ep);
        int64_t batch = min_int(16, init_terms / 4);
        for (int64_t b = 0; b < batch; ++b) {
            int64_t n_cls = static_cast<int64_t>(eg.classes.size());
            if (n_cls > 0) {
                auto a = eg.classes[static_cast<size_t>(rng.next_mod(n_cls))];
                auto bv = eg.classes[static_cast<size_t>(rng.next_mod(n_cls))];
                (void)eg.add_node(OP_SUB, 0, {a, bv});
            }
        }
    }
    eg.rebuild();

    int64_t counts[2] = {0, 0};
    int64_t g_hash = verify_egraph(eg, counts);
    chk = mix_hash(chk, g_hash);
    chk = mix_hash(chk, counts[0]);
    chk = mix_hash(chk, counts[1]);
    chk = mix_hash(chk, stats.nodes_created);
    chk = mix_hash(chk, stats.nodes_deduped);
    chk = mix_hash(chk, stats.merges);
    chk = mix_hash(chk, stats.rebuilds);
    chk = mix_hash(chk, stats.rewrites_applied);
    chk = mix_hash(chk, stats.probes_done);
    chk = mix_hash(chk, stats.probe_hits);
    chk = mix_hash(chk, stats.probe_acc);
    int64_t t2 = now_ns();

    c_zero.reset();
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    eg.teardown();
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
                  << stats.nodes_deduped << " "
                  << stats.merges << " "
                  << stats.rebuilds << " "
                  << stats.rewrites_applied << " "
                  << stats.probes_done << " "
                  << stats.probe_hits << " "
                  << stats.probe_acc << " "
                  << epochs << "\n";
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
    int64_t init_terms = clamp_int(arg_or_default(argc, argv, 3, 256), 8, 20000);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 4, 8), 1, 100);
    int64_t rewrites_per_epoch = clamp_int(arg_or_default(argc, argv, 5, 200), 4, 20000);
    int64_t probes_per_epoch = clamp_int(arg_or_default(argc, argv, 6, 2000), 8, 500000);
    int64_t seed = arg_or_default(argc, argv, 7, 20210101);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(init_terms, epochs, rewrites_per_epoch, probes_per_epoch, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in egraph_congruence");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(init_terms, epochs, rewrites_per_epoch, probes_per_epoch, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in egraph_congruence");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << init_terms << " " << epochs << " "
              << rewrites_per_epoch << " " << probes_per_epoch << " "
              << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
