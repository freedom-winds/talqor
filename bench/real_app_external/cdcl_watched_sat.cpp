// External Benchmark (Group B.2, C++17 Reference): Chaff-Style 2-Watched-Literal CDCL SAT Solver
//
// Bit-for-bit parity counterpart to `cdcl_watched_sat.tq`.
// Uses `std::shared_ptr` across all cyclic watch/clause/reason references with
// explicit manual cycle breaking on learned-clause deletion and instance drop.
//
// Build:
//   G:\Programs\LLVM\bin\clang++.exe -O2 -flto -fuse-ld=lld -std=c++17 -Wall -Wextra -Werror cdcl_watched_sat.cpp -o cdcl_watched_sat_cpp.exe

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
constexpr int64_t ACTIVITY_RESCALE_LIMIT = 1000000000LL;
constexpr int64_t INITIAL_VAR_INC = 1024LL;
constexpr int64_t INITIAL_CLAUSE_INC = 1024LL;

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

inline int64_t lit_pos(int64_t v) { return v * 2; }
inline int64_t lit_neg_var(int64_t v) { return v * 2 + 1; }
inline int64_t lit_var(int64_t lit) { return lit >> 1; }
inline int64_t lit_sign(int64_t lit) { return lit & 1; }
inline int64_t lit_neg(int64_t lit) { return bit_xor(lit, 1); }

int64_t luby(int64_t y) {
    int64_t size = 1;
    int64_t seq = 0;
    while (size < y + 1) {
        seq++;
        size = 2 * size + 1;
    }
    int64_t cur = y;
    while (size - 1 != cur) {
        size = (size - 1) >> 1;
        seq--;
        cur = cur % size;
    }
    return int64_t{1} << seq;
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

struct Clause;
struct VarNode;

struct WatchNode {
    std::shared_ptr<Clause> clause;
    std::shared_ptr<VarNode> owner;
    int64_t lit;
    int64_t slot;
    std::shared_ptr<WatchNode> prev;
    std::shared_ptr<WatchNode> next;

    WatchNode(std::shared_ptr<Clause> c, std::shared_ptr<VarNode> o, int64_t l, int64_t s)
        : clause(std::move(c)), owner(std::move(o)), lit(l), slot(s) {}
};

inline std::shared_ptr<WatchNode> req_wnode(const std::shared_ptr<WatchNode>& w) {
    if (!w) giveup("Unexpected null WatchNode pointer in cdcl_watched_sat");
    return w;
}

inline std::shared_ptr<Clause> req_clause(const std::shared_ptr<Clause>& c) {
    if (!c) giveup("Unexpected null Clause pointer in cdcl_watched_sat");
    return c;
}

inline std::shared_ptr<VarNode> req_var(const std::shared_ptr<VarNode>& v) {
    if (!v) giveup("Unexpected null VarNode pointer in cdcl_watched_sat");
    return v;
}

struct WatchList {
    std::shared_ptr<WatchNode> head;
    int64_t count = 0;

    WatchList() {
        auto sentinel = std::make_shared<WatchNode>(nullptr, nullptr, -1, -1);
        sentinel->prev = sentinel;
        sentinel->next = sentinel;
        head = std::move(sentinel);
    }

    void push_back(const std::shared_ptr<WatchNode>& node) {
        auto tail = req_wnode(head->prev);
        node->prev = tail;
        node->next = head;
        tail->next = node;
        head->prev = node;
        count++;
    }

    void unlink(const std::shared_ptr<WatchNode>& node) {
        auto p = req_wnode(node->prev);
        auto n = req_wnode(node->next);
        p->next = n;
        n->prev = p;
        node->prev.reset();
        node->next.reset();
        count--;
    }

    void teardown() {
        if (!head) return;
        auto cur = head->next;
        while (cur && cur != head) {
            auto nxt = cur->next;
            cur->clause.reset();
            cur->owner.reset();
            cur->prev.reset();
            cur->next.reset();
            cur = nxt;
        }
        head->prev.reset();
        head->next.reset();
        head.reset();
        count = 0;
    }
};

struct Clause {
    int64_t id;
    std::vector<int64_t> lits;
    std::shared_ptr<WatchNode> w0;
    std::shared_ptr<WatchNode> w1;
    bool is_learned;
    int64_t lbd;
    int64_t activity = 0;
    int64_t locked = 0;
    bool alive = true;

    Clause(int64_t id_, std::vector<int64_t> lits_, bool learned_, int64_t lbd_)
        : id(id_), lits(std::move(lits_)), is_learned(learned_), lbd(lbd_) {}
};

void break_clause_cycle(const std::shared_ptr<Clause>& c) {
    if (c->w0) {
        c->w0->clause.reset();
        c->w0->owner.reset();
        c->w0->prev.reset();
        c->w0->next.reset();
        c->w0.reset();
    }
    if (c->w1) {
        c->w1->clause.reset();
        c->w1->owner.reset();
        c->w1->prev.reset();
        c->w1->next.reset();
        c->w1.reset();
    }
}

struct VarNode {
    int64_t id;
    int64_t value = -1;
    int64_t level = -1;
    std::shared_ptr<Clause> reason;
    int64_t activity = 0;
    int64_t phase = 0;
    std::shared_ptr<WatchList> watch_pos;
    std::shared_ptr<WatchList> watch_neg;

    explicit VarNode(int64_t id_)
        : id(id_),
          watch_pos(std::make_shared<WatchList>()),
          watch_neg(std::make_shared<WatchList>()) {}
};

struct SatStats {
    int64_t sat_count = 0;
    int64_t unsat_count = 0;
    int64_t decisions = 0;
    int64_t propagations = 0;
    int64_t conflicts = 0;
    int64_t learned_total = 0;
    int64_t clauses_deleted = 0;
    int64_t reduce_runs = 0;
    int64_t restarts = 0;
    int64_t watches_visited = 0;
};

struct Solver {
    int64_t n_vars;
    std::vector<std::shared_ptr<VarNode>> vars;
    std::vector<std::shared_ptr<Clause>> orig_clauses;
    std::vector<std::shared_ptr<Clause>> learned_clauses;
    std::vector<int64_t> trail;
    int64_t trail_len = 0;
    int64_t qhead = 0;
    int64_t decision_level = 0;
    int64_t next_clause_id = 1;
    int64_t var_inc = INITIAL_VAR_INC;
    int64_t clause_inc = INITIAL_CLAUSE_INC;
    std::vector<bool> seen;
    std::vector<int64_t> level_stamp;
    int64_t stamp_tick = 1;
    int64_t reduce_limit = 64;
    bool ok = true;
    SatStats& stats;

    Solver(int64_t nv, SatStats& st)
        : n_vars(nv),
          trail(static_cast<size_t>(nv + 4), 0),
          seen(static_cast<size_t>(nv), false),
          level_stamp(static_cast<size_t>(nv + 4), 0),
          stats(st) {
        vars.reserve(static_cast<size_t>(nv));
        for (int64_t i = 0; i < nv; ++i) {
            vars.push_back(std::make_shared<VarNode>(i));
        }
    }

    void teardown() {
        for (auto& c : orig_clauses) break_clause_cycle(c);
        for (auto& c : learned_clauses) break_clause_cycle(c);
        orig_clauses.clear();
        learned_clauses.clear();
        for (auto& v : vars) {
            v->reason.reset();
            if (v->watch_pos) v->watch_pos->teardown();
            if (v->watch_neg) v->watch_neg->teardown();
        }
        vars.clear();
    }
};

int64_t lit_value(const std::vector<std::shared_ptr<VarNode>>& vars, int64_t lit) {
    int64_t val = vars[static_cast<size_t>(lit_var(lit))]->value;
    if (val < 0) return -1;
    if (lit_sign(lit) == 0) return val;
    return 1 - val;
}

std::shared_ptr<WatchList> get_watch_list(const std::shared_ptr<VarNode>& v, int64_t sign) {
    return (sign == 0) ? v->watch_pos : v->watch_neg;
}

void attach_clause_watches(Solver& solver, const std::shared_ptr<Clause>& c) {
    int64_t l0 = c->lits[0];
    int64_t l1 = c->lits[1];
    auto v0 = solver.vars[static_cast<size_t>(lit_var(l0))];
    auto v1 = solver.vars[static_cast<size_t>(lit_var(l1))];
    auto w0 = std::make_shared<WatchNode>(c, v0, l0, 0);
    auto w1 = std::make_shared<WatchNode>(c, v1, l1, 1);
    c->w0 = w0;
    c->w1 = w1;
    get_watch_list(v0, lit_sign(l0))->push_back(w0);
    get_watch_list(v1, lit_sign(l1))->push_back(w1);
}

bool enqueue_lit(Solver& solver, int64_t lit, const std::shared_ptr<Clause>& reason) {
    auto v = solver.vars[static_cast<size_t>(lit_var(lit))];
    int64_t target = 1 - lit_sign(lit);
    if (v->value >= 0) return v->value == target;
    v->value = target;
    v->level = solver.decision_level;
    v->reason = reason;
    if (reason) reason->locked++;
    solver.trail[static_cast<size_t>(solver.trail_len)] = lit;
    solver.trail_len++;
    return true;
}

void add_original_clause(Solver& solver, std::vector<int64_t> lits) {
    if (!solver.ok) return;
    if (lits.empty()) {
        solver.ok = false;
        return;
    }
    int64_t cid = solver.next_clause_id++;
    auto c = std::make_shared<Clause>(cid, std::move(lits), false, 0);
    solver.orig_clauses.push_back(c);
    if (c->lits.size() == 1) {
        if (!enqueue_lit(solver, c->lits[0], nullptr)) solver.ok = false;
    } else {
        attach_clause_watches(solver, c);
    }
}

void bump_var_activity(Solver& solver, const std::shared_ptr<VarNode>& v) {
    v->activity += solver.var_inc;
    if (v->activity > ACTIVITY_RESCALE_LIMIT) {
        for (int64_t i = 0; i < solver.n_vars; ++i) {
            solver.vars[static_cast<size_t>(i)]->activity >>= 10;
        }
        solver.var_inc >>= 10;
        if (solver.var_inc < 1) solver.var_inc = 1;
    }
}

void bump_clause_activity(Solver& solver, const std::shared_ptr<Clause>& c) {
    if (!c->is_learned) return;
    c->activity += solver.clause_inc;
    if (c->activity > ACTIVITY_RESCALE_LIMIT) {
        for (auto& lc : solver.learned_clauses) {
            lc->activity >>= 10;
        }
        solver.clause_inc >>= 10;
        if (solver.clause_inc < 1) solver.clause_inc = 1;
    }
}

void decay_activities(Solver& solver) {
    solver.var_inc = (solver.var_inc * 105) / 100;
    if (solver.var_inc > ACTIVITY_RESCALE_LIMIT / 64) {
        for (int64_t i = 0; i < solver.n_vars; ++i) {
            solver.vars[static_cast<size_t>(i)]->activity >>= 10;
        }
        solver.var_inc >>= 10;
        if (solver.var_inc < 1) solver.var_inc = 1;
    }
    solver.clause_inc = (solver.clause_inc * 102) / 100;
    if (solver.clause_inc > ACTIVITY_RESCALE_LIMIT / 64) {
        for (auto& lc : solver.learned_clauses) {
            lc->activity >>= 10;
        }
        solver.clause_inc >>= 10;
        if (solver.clause_inc < 1) solver.clause_inc = 1;
    }
}

std::shared_ptr<Clause> propagate(Solver& solver) {
    while (solver.qhead < solver.trail_len) {
        int64_t p = solver.trail[static_cast<size_t>(solver.qhead)];
        solver.qhead++;
        int64_t false_lit = lit_neg(p);
        auto fv = solver.vars[static_cast<size_t>(lit_var(false_lit))];
        auto wl = get_watch_list(fv, lit_sign(false_lit));

        auto cur = req_wnode(wl->head->next);
        while (cur != wl->head) {
            auto nxt = req_wnode(cur->next);
            auto c = req_clause(cur->clause);
            solver.stats.watches_visited++;

            if (c->lits[0] == false_lit) {
                int64_t tmp_l = c->lits[0];
                c->lits[0] = c->lits[1];
                c->lits[1] = tmp_l;
                auto tw0 = c->w0;
                auto tw1 = c->w1;
                c->w0 = tw1;
                c->w1 = tw0;
                if (c->w0) req_wnode(c->w0)->slot = 0;
                if (c->w1) req_wnode(c->w1)->slot = 1;
            }

            int64_t first = c->lits[0];
            if (lit_value(solver.vars, first) == 1) {
                cur = nxt;
                continue;
            }

            bool found_rep = false;
            for (size_t k = 2; k < c->lits.size(); ++k) {
                if (lit_value(solver.vars, c->lits[k]) != 0) {
                    int64_t rep = c->lits[k];
                    c->lits[k] = c->lits[1];
                    c->lits[1] = rep;
                    wl->unlink(cur);
                    auto rv = solver.vars[static_cast<size_t>(lit_var(rep))];
                    cur->lit = rep;
                    cur->owner = rv;
                    get_watch_list(rv, lit_sign(rep))->push_back(cur);
                    found_rep = true;
                    break;
                }
            }

            if (!found_rep) {
                int64_t first_val = lit_value(solver.vars, first);
                if (first_val == 0) return c;
                enqueue_lit(solver, first, c);
                solver.stats.propagations++;
            }
            cur = nxt;
        }
    }
    return nullptr;
}

void backtrack_to(Solver& solver, int64_t target_level) {
    while (solver.trail_len > 0) {
        int64_t lit = solver.trail[static_cast<size_t>(solver.trail_len - 1)];
        auto v = solver.vars[static_cast<size_t>(lit_var(lit))];
        if (v->level <= target_level) break;
        solver.trail_len--;
        if (v->reason) {
            v->reason->locked--;
            v->reason.reset();
        }
        v->phase = v->value;
        v->value = -1;
        v->level = -1;
    }
    solver.qhead = solver.trail_len;
    solver.decision_level = target_level;
}

void analyze_conflict(
    Solver& solver,
    const std::shared_ptr<Clause>& initial_confl,
    std::vector<int64_t>& out_learned,
    int64_t out_meta[2]
) {
    int64_t counter = 0;
    int64_t p_var = -1;
    int64_t p_lit = -1;
    int64_t idx = solver.trail_len - 1;
    auto confl = initial_confl;

    out_learned.push_back(0);

    while (true) {
        if (confl) {
            bump_clause_activity(solver, confl);
            for (int64_t q : confl->lits) {
                int64_t qv = lit_var(q);
                if (qv == p_var) continue;
                auto v = solver.vars[static_cast<size_t>(qv)];
                if (!solver.seen[static_cast<size_t>(qv)] && v->level > 0) {
                    bump_var_activity(solver, v);
                    solver.seen[static_cast<size_t>(qv)] = true;
                    if (v->level >= solver.decision_level) {
                        counter++;
                    } else {
                        out_learned.push_back(q);
                    }
                }
            }
        }

        while (!solver.seen[static_cast<size_t>(lit_var(solver.trail[static_cast<size_t>(idx)]))]) {
            idx--;
        }
        p_lit = solver.trail[static_cast<size_t>(idx)];
        p_var = lit_var(p_lit);
        idx--;
        confl = solver.vars[static_cast<size_t>(p_var)]->reason;
        solver.seen[static_cast<size_t>(p_var)] = false;
        counter--;
        if (counter <= 0) break;
    }

    out_learned[0] = lit_neg(p_lit);

    int64_t bt_level = 0;
    if (out_learned.size() > 1) {
        size_t max_i = 1;
        bt_level = solver.vars[static_cast<size_t>(lit_var(out_learned[1]))]->level;
        for (size_t i = 2; i < out_learned.size(); ++i) {
            int64_t lv = solver.vars[static_cast<size_t>(lit_var(out_learned[i]))]->level;
            if (lv > bt_level) {
                bt_level = lv;
                max_i = i;
            }
        }
        int64_t tmp = out_learned[1];
        out_learned[1] = out_learned[max_i];
        out_learned[max_i] = tmp;
    }

    solver.stamp_tick++;
    int64_t tick = solver.stamp_tick;
    int64_t lbd = 0;
    for (int64_t lit : out_learned) {
        size_t lv = static_cast<size_t>(solver.vars[static_cast<size_t>(lit_var(lit))]->level);
        if (solver.level_stamp[lv] != tick) {
            solver.level_stamp[lv] = tick;
            lbd++;
        }
        solver.seen[static_cast<size_t>(lit_var(lit))] = false;
    }

    out_meta[0] = bt_level;
    out_meta[1] = lbd;
}

void reduce_learned_db(Solver& solver) {
    solver.stats.reduce_runs++;
    size_t n = solver.learned_clauses.size();
    if (n < 8) return;

    int64_t sum_act = 0;
    int64_t eligible = 0;
    for (const auto& c : solver.learned_clauses) {
        if (c->locked == 0 && c->lits.size() > 2 && c->lbd > 2) {
            sum_act += c->activity;
            eligible++;
        }
    }
    if (eligible < 4) {
        solver.reduce_limit += 24;
        return;
    }
    int64_t avg_act = sum_act / eligible;

    std::vector<std::shared_ptr<Clause>> kept;
    kept.reserve(n);
    int64_t deleted_now = 0;
    int64_t target_del = eligible / 2;
    for (size_t i = 0; i < n; ++i) {
        auto& c = solver.learned_clauses[i];
        bool can_del = (c->locked == 0 && c->lits.size() > 2 && c->lbd > 2);
        if (can_del && (deleted_now < target_del || c->activity < avg_act) && (c->activity <= avg_act || (i & 1) == 0)) {
            c->alive = false;
            if (c->w0) {
                auto w0 = req_wnode(c->w0);
                auto o0 = req_var(w0->owner);
                get_watch_list(o0, lit_sign(w0->lit))->unlink(w0);
            }
            if (c->w1) {
                auto w1 = req_wnode(c->w1);
                auto o1 = req_var(w1->owner);
                get_watch_list(o1, lit_sign(w1->lit))->unlink(w1);
            }
            // Explicit manual cycle breaking for C++17 std::shared_ptr.
            break_clause_cycle(c);
            deleted_now++;
            solver.stats.clauses_deleted++;
        } else {
            kept.push_back(std::move(c));
        }
    }
    solver.learned_clauses = std::move(kept);
    solver.reduce_limit = static_cast<int64_t>(solver.learned_clauses.size()) + 48;
}

int64_t pick_decision_var(const Solver& solver) {
    int64_t best = -1;
    int64_t best_act = -1;
    for (int64_t i = 0; i < solver.n_vars; ++i) {
        const auto& v = solver.vars[static_cast<size_t>(i)];
        if (v->value < 0) {
            if (best < 0 || v->activity > best_act) {
                best = i;
                best_act = v->activity;
            }
        }
    }
    return best;
}

bool solve_instance(Solver& solver) {
    if (!solver.ok) return false;
    int64_t restart_idx = 0;
    int64_t conflicts_since_restart = 0;
    int64_t restart_bound = 32 * luby(restart_idx);
    int64_t meta[2] = {0, 0};

    while (true) {
        auto confl = propagate(solver);
        if (confl) {
            solver.stats.conflicts++;
            conflicts_since_restart++;
            if (solver.decision_level == 0) {
                solver.ok = false;
                return false;
            }

            std::vector<int64_t> learned;
            analyze_conflict(solver, confl, learned, meta);
            int64_t bt_level = meta[0];
            int64_t lbd = meta[1];
            backtrack_to(solver, bt_level);

            if (learned.size() == 1) {
                if (!enqueue_lit(solver, learned[0], nullptr)) {
                    solver.ok = false;
                    return false;
                }
            } else {
                int64_t cid = solver.next_clause_id++;
                int64_t first_lit = learned[0];
                auto nc = std::make_shared<Clause>(cid, std::move(learned), true, lbd);
                nc->activity = solver.clause_inc;
                solver.learned_clauses.push_back(nc);
                solver.stats.learned_total++;
                attach_clause_watches(solver, nc);
                enqueue_lit(solver, first_lit, nc);
            }
            decay_activities(solver);
        } else {
            if (static_cast<int64_t>(solver.learned_clauses.size()) >= solver.reduce_limit) {
                reduce_learned_db(solver);
            }
            if (conflicts_since_restart >= restart_bound) {
                solver.stats.restarts++;
                restart_idx++;
                conflicts_since_restart = 0;
                restart_bound = 32 * luby(restart_idx);
                backtrack_to(solver, 0);
                continue;
            }

            int64_t dec_v = pick_decision_var(solver);
            if (dec_v < 0) return true;
            solver.stats.decisions++;
            solver.decision_level++;
            int64_t ph = solver.vars[static_cast<size_t>(dec_v)]->phase;
            int64_t dec_lit = (ph == 0) ? lit_neg_var(dec_v) : lit_pos(dec_v);
            enqueue_lit(solver, dec_lit, nullptr);
        }
    }
}

void verify_model(const Solver& solver) {
    for (int64_t i = 0; i < solver.n_vars; ++i) {
        if (solver.vars[static_cast<size_t>(i)]->value < 0) {
            giveup("Unassigned variable in SAT model in cdcl_watched_sat");
        }
    }
    for (const auto& c : solver.orig_clauses) {
        bool sat = false;
        for (int64_t lit : c->lits) {
            if (lit_value(solver.vars, lit) == 1) {
                sat = true;
                break;
            }
        }
        if (!sat) giveup("SAT model falsifies an original clause in cdcl_watched_sat");
    }
}

std::unique_ptr<Solver> build_php(int64_t pigeons, int64_t holes, SatStats& stats) {
    auto solver = std::make_unique<Solver>(pigeons * holes, stats);
    for (int64_t i = 0; i < pigeons; ++i) {
        std::vector<int64_t> cls;
        cls.reserve(static_cast<size_t>(holes));
        for (int64_t j = 0; j < holes; ++j) {
            cls.push_back(lit_pos(i * holes + j));
        }
        add_original_clause(*solver, std::move(cls));
    }
    for (int64_t j = 0; j < holes; ++j) {
        for (int64_t i1 = 0; i1 < pigeons; ++i1) {
            for (int64_t i2 = i1 + 1; i2 < pigeons; ++i2) {
                add_original_clause(*solver, {lit_neg_var(i1 * holes + j), lit_neg_var(i2 * holes + j)});
            }
        }
    }
    return solver;
}

std::unique_ptr<Solver> build_graph_3col(int64_t n_nodes, bool force_unsat, LehmerRng& rng, SatStats& stats) {
    auto solver = std::make_unique<Solver>(n_nodes * 3, stats);
    std::vector<int64_t> planted(static_cast<size_t>(n_nodes), 0);
    for (int64_t u = 0; u < n_nodes; ++u) {
        planted[static_cast<size_t>(u)] = rng.next_mod(3);
        add_original_clause(*solver, {lit_pos(u * 3), lit_pos(u * 3 + 1), lit_pos(u * 3 + 2)});
        add_original_clause(*solver, {lit_neg_var(u * 3), lit_neg_var(u * 3 + 1)});
        add_original_clause(*solver, {lit_neg_var(u * 3), lit_neg_var(u * 3 + 2)});
        add_original_clause(*solver, {lit_neg_var(u * 3 + 1), lit_neg_var(u * 3 + 2)});
    }

    int64_t edge_count = n_nodes * 3;
    for (int64_t e = 0; e < edge_count; ++e) {
        int64_t u = rng.next_mod(n_nodes);
        int64_t v = rng.next_mod(n_nodes);
        if (u == v) continue;
        if (!force_unsat && planted[static_cast<size_t>(u)] == planted[static_cast<size_t>(v)]) continue;
        for (int64_t c = 0; c < 3; ++c) {
            add_original_clause(*solver, {lit_neg_var(u * 3 + c), lit_neg_var(v * 3 + c)});
        }
    }
    if (force_unsat && n_nodes >= 4) {
        for (int64_t i = 0; i < 4; ++i) {
            for (int64_t j = i + 1; j < 4; ++j) {
                for (int64_t c = 0; c < 3; ++c) {
                    add_original_clause(*solver, {lit_neg_var(i * 3 + c), lit_neg_var(j * 3 + c)});
                }
            }
        }
    }
    return solver;
}

std::unique_ptr<Solver> build_random_3sat(int64_t n_vars, LehmerRng& rng, SatStats& stats) {
    auto solver = std::make_unique<Solver>(n_vars, stats);
    int64_t n_clauses = (n_vars * 425) / 100;
    for (int64_t c = 0; c < n_clauses; ++c) {
        int64_t v0 = rng.next_mod(n_vars);
        int64_t v1 = rng.next_mod(n_vars);
        while (v1 == v0) v1 = rng.next_mod(n_vars);
        int64_t v2 = rng.next_mod(n_vars);
        while (v2 == v0 || v2 == v1) v2 = rng.next_mod(n_vars);
        int64_t l0 = v0 * 2 + rng.next_mod(2);
        int64_t l1 = v1 * 2 + rng.next_mod(2);
        int64_t l2 = v2 * 2 + rng.next_mod(2);
        add_original_clause(*solver, {l0, l1, l2});
    }
    return solver;
}

int64_t run_single_instance(int64_t idx, int64_t sat_vars, int64_t php_holes, LehmerRng& rng, SatStats& stats) {
    int64_t kind = idx % 3;
    std::unique_ptr<Solver> s;
    if (kind == 0) {
        s = build_php(php_holes, php_holes - 1, stats);
    } else if (kind == 1) {
        bool force_unsat = ((idx / 3) & 1) == 1;
        s = build_graph_3col(18, force_unsat, rng, stats);
    } else {
        s = build_random_3sat(sat_vars, rng, stats);
    }

    bool is_sat = solve_instance(*s);
    if (is_sat) {
        if (kind == 0) giveup("PHP(p, p-1) erroneously reported SAT in cdcl_watched_sat");
        if (kind == 1 && ((idx / 3) & 1) == 1) giveup("K4-augmented 3-coloring erroneously reported SAT in cdcl_watched_sat");
        verify_model(*s);
        stats.sat_count++;
    } else {
        if (kind == 1 && ((idx / 3) & 1) == 0) giveup("Planted 3-coloring erroneously reported UNSAT in cdcl_watched_sat");
        stats.unsat_count++;
    }

    int64_t inst_chk = 19;
    if (is_sat) {
        inst_chk = mix_hash(inst_chk, 1);
        for (int64_t v = 0; v < s->n_vars; ++v) {
            inst_chk = mix_hash(inst_chk, s->vars[static_cast<size_t>(v)]->value);
        }
    } else {
        inst_chk = mix_hash(inst_chk, 0);
    }
    inst_chk = mix_hash(inst_chk, static_cast<int64_t>(s->learned_clauses.size()));
    s->teardown();
    return inst_chk;
}

int64_t run_once(int64_t num_instances, int64_t sat_vars, int64_t php_holes, int64_t seed, bool do_report) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    SatStats stats;
    int64_t t1 = now_ns();

    int64_t chk = 137;
    for (int64_t idx = 0; idx < num_instances; ++idx) {
        chk = mix_hash(chk, run_single_instance(idx, sat_vars, php_holes, rng, stats));
    }

    chk = mix_hash(chk, stats.sat_count);
    chk = mix_hash(chk, stats.unsat_count);
    chk = mix_hash(chk, stats.decisions);
    chk = mix_hash(chk, stats.propagations);
    chk = mix_hash(chk, stats.conflicts);
    chk = mix_hash(chk, stats.learned_total);
    chk = mix_hash(chk, stats.clauses_deleted);
    chk = mix_hash(chk, stats.reduce_runs);
    chk = mix_hash(chk, stats.restarts);
    chk = mix_hash(chk, stats.watches_visited);
    int64_t t2 = now_ns();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << stats.sat_count << " "
                  << stats.unsat_count << " "
                  << stats.decisions << " "
                  << stats.propagations << " "
                  << stats.conflicts << " "
                  << stats.learned_total << " "
                  << stats.clauses_deleted << " "
                  << stats.reduce_runs << " "
                  << stats.restarts << " "
                  << stats.watches_visited << "\n";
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
    int64_t num_instances = clamp_int(arg_or_default(argc, argv, 3, 15), 1, 100);
    int64_t sat_vars = clamp_int(arg_or_default(argc, argv, 4, 60), 12, 120);
    int64_t php_holes = clamp_int(arg_or_default(argc, argv, 5, 6), 3, 8);
    int64_t seed = arg_or_default(argc, argv, 6, 20010618);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(num_instances, sat_vars, php_holes, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in cdcl_watched_sat");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(num_instances, sat_vars, php_holes, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in cdcl_watched_sat");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << num_instances << " " << sat_vars << " "
              << php_holes << " " << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
