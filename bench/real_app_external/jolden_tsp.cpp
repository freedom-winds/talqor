// External Benchmark (Group B.1, C++17 Reference): Olden / JOlden `TSP`
//
// Bit-for-bit parity counterpart to `jolden_tsp.tq`.
// Uses `std::shared_ptr` across all links (`City.{left,right,next,prev}`) with
// explicit manual cycle breaking on detached sub-tours and final drop.
//
// Build:
//   G:\Programs\LLVM\bin\clang++.exe -O2 -flto -fuse-ld=lld -std=c++17 -Wall -Wextra -Werror jolden_tsp.cpp -o jolden_tsp_cpp.exe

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
constexpr int64_t COORD_MAX = 16383LL;
constexpr int64_t DIST_SCALE = 256LL;
constexpr int64_t CONQUER_SIZE = 24LL;
constexpr int64_t TWO_OPT_WIN = 20LL;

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

int64_t isqrt64(int64_t n) {
    if (n <= 0) return 0;
    if (n < 4) return 1;
    int64_t x = n;
    int64_t y = (x + 1) / 2;
    while (y < x) {
        x = y;
        y = (x + n / x) / 2;
    }
    return x;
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

struct City {
    int64_t id;
    int64_t x;
    int64_t y;
    int64_t sz;
    std::shared_ptr<City> left;
    std::shared_ptr<City> right;
    std::shared_ptr<City> next;
    std::shared_ptr<City> prev;

    City(int64_t id_, int64_t x_, int64_t y_, int64_t sz_)
        : id(id_), x(x_), y(y_), sz(sz_) {}
};

struct TspStats {
    int64_t next_city_id = 1;
    int64_t cities_built = 0;
    int64_t cities_evicted = 0;
    int64_t conquer_calls = 0;
    int64_t merge_calls = 0;
    int64_t two_opt_swaps = 0;
    int64_t subtour_rebuilds = 0;
    int64_t tour_len_final = 0;
};

inline std::shared_ptr<City> req_city(const std::shared_ptr<City>& c) {
    if (!c) giveup("Unexpected null City pointer");
    return c;
}

int64_t dist_fp(const std::shared_ptr<City>& a, const std::shared_ptr<City>& b) {
    int64_t dx = a->x - b->x;
    int64_t dy = a->y - b->y;
    return isqrt64((dx * dx + dy * dy) * DIST_SCALE);
}

int64_t median_coord(int64_t lo, int64_t hi, LehmerRng& rng) {
    if (hi <= lo) return lo;
    int64_t span = hi - lo;
    int64_t quarter = span / 4;
    int64_t mid = lo + span / 2;
    int64_t jitter = rng.next_mod(2 * quarter + 1) - quarter;
    return clamp_int(mid + jitter, lo, hi);
}

std::shared_ptr<City> build_tree(
    int64_t n,
    int64_t dir,
    int64_t min_x,
    int64_t max_x,
    int64_t min_y,
    int64_t max_y,
    LehmerRng& rng,
    TspStats& stats
) {
    if (n <= 0) return nullptr;
    int64_t left_n = (n - 1) / 2;
    int64_t right_n = (n - 1) - left_n;
    int64_t cx = 0;
    int64_t cy = 0;
    std::shared_ptr<City> left_c;
    std::shared_ptr<City> right_c;
    if (dir == 0) {
        int64_t med = median_coord(min_x, max_x, rng);
        cx = med;
        cy = min_y + rng.next_mod(max_y - min_y + 1);
        left_c = build_tree(left_n, 1, min_x, med, min_y, max_y, rng, stats);
        right_c = build_tree(right_n, 1, med, max_x, min_y, max_y, rng, stats);
    } else {
        int64_t med = median_coord(min_y, max_y, rng);
        cx = min_x + rng.next_mod(max_x - min_x + 1);
        cy = med;
        left_c = build_tree(left_n, 0, min_x, max_x, min_y, med, rng, stats);
        right_c = build_tree(right_n, 0, min_x, max_x, med, max_y, rng, stats);
    }
    int64_t cid = stats.next_city_id++;
    stats.cities_built++;
    auto node = std::make_shared<City>(cid, cx, cy, n);
    node->left = std::move(left_c);
    node->right = std::move(right_c);
    return node;
}

void collect_and_detach_subtree(const std::shared_ptr<City>& root, std::vector<std::shared_ptr<City>>& out_nodes) {
    out_nodes.push_back(root);
    size_t qi = 0;
    while (qi < out_nodes.size()) {
        auto cur = out_nodes[qi++];
        auto lc = std::move(cur->left);
        auto rc = std::move(cur->right);
        cur->left.reset();
        cur->right.reset();
        if (lc) out_nodes.push_back(std::move(lc));
        if (rc) out_nodes.push_back(std::move(rc));
    }
}

std::shared_ptr<City> conquer_subtree(const std::shared_ptr<City>& root, TspStats& stats) {
    stats.conquer_calls++;
    std::vector<std::shared_ptr<City>> nodes;
    collect_and_detach_subtree(root, nodes);

    auto head = nodes[0];
    head->next = head;
    head->prev = head;

    for (size_t i = 1; i < nodes.size(); ++i) {
        const auto& c = nodes[i];
        auto best_p = head;
        int64_t best_inc = dist_fp(head, c) + dist_fp(c, req_city(head->next)) - dist_fp(head, req_city(head->next));
        auto cur = req_city(head->next);
        while (cur != head) {
            auto nxt = req_city(cur->next);
            int64_t inc = dist_fp(cur, c) + dist_fp(c, nxt) - dist_fp(cur, nxt);
            if (inc < best_inc || (inc == best_inc && cur->id < best_p->id)) {
                best_inc = inc;
                best_p = cur;
            }
            cur = nxt;
        }
        auto after = req_city(best_p->next);
        c->prev = best_p;
        c->next = after;
        best_p->next = c;
        after->prev = c;
    }
    return head;
}

std::shared_ptr<City> closest_in_ring(const std::shared_ptr<City>& ring, const std::shared_ptr<City>& target) {
    auto best = ring;
    int64_t best_d = dist_fp(ring, target);
    auto cur = req_city(ring->next);
    while (cur != ring) {
        int64_t d = dist_fp(cur, target);
        if (d < best_d || (d == best_d && cur->id < best->id)) {
            best_d = d;
            best = cur;
        }
        cur = req_city(cur->next);
    }
    return best;
}

void reverse_ring(const std::shared_ptr<City>& head) {
    auto cur = head;
    while (true) {
        auto old_next = req_city(cur->next);
        auto old_prev = req_city(cur->prev);
        cur->next = old_prev;
        cur->prev = old_next;
        cur = old_next;
        if (cur == head) break;
    }
}

std::shared_ptr<City> merge_rings(
    const std::shared_ptr<City>& pivot,
    const std::shared_ptr<City>& ring_a,
    const std::shared_ptr<City>& ring_b,
    TspStats& stats
) {
    stats.merge_calls++;
    pivot->left.reset();
    pivot->right.reset();

    auto p = closest_in_ring(ring_a, pivot);
    auto q = closest_in_ring(ring_b, pivot);

    auto pa = req_city(p->prev);
    auto pn = req_city(p->next);
    auto qa = req_city(q->prev);
    auto qn = req_city(q->next);

    int64_t d_p_pn = dist_fp(p, pn);
    int64_t d_pa_p = dist_fp(pa, p);
    int64_t d_q_qn = dist_fp(q, qn);
    int64_t d_qa_q = dist_fp(qa, q);
    int64_t d_p_piv = dist_fp(p, pivot);
    int64_t d_pa_piv = dist_fp(pa, pivot);
    int64_t d_q_piv = dist_fp(q, pivot);
    int64_t d_qa_piv = dist_fp(qa, pivot);
    int64_t d_qn_piv = dist_fp(qn, pivot);

    int64_t c0 = d_p_piv + d_qn_piv + dist_fp(q, pn) - d_p_pn - d_q_qn;
    int64_t c1 = d_pa_piv + d_q_piv + dist_fp(qa, p) - d_pa_p - d_qa_q;
    int64_t c2 = d_p_piv + d_q_piv + dist_fp(qn, pn) - d_p_pn - d_q_qn;
    int64_t c3 = d_pa_piv + d_qa_piv + dist_fp(q, p) - d_pa_p - d_qa_q;

    int64_t best_mode = 0;
    int64_t best_cost = c0;
    if (c1 < best_cost) { best_cost = c1; best_mode = 1; }
    if (c2 < best_cost) { best_cost = c2; best_mode = 2; }
    if (c3 < best_cost) { best_cost = c3; best_mode = 3; }

    auto a_end = p;
    auto a_start = pn;
    auto b_start = qn;
    auto b_end = q;

    if (best_mode == 1) {
        a_end = pa;
        a_start = p;
        b_start = q;
        b_end = qa;
    } else if (best_mode == 2) {
        reverse_ring(ring_b);
        a_end = p;
        a_start = pn;
        b_start = q;
        b_end = qn;
    } else if (best_mode == 3) {
        reverse_ring(ring_b);
        a_end = pa;
        a_start = p;
        b_start = qa;
        b_end = q;
    }

    a_end->next = pivot;
    pivot->prev = a_end;
    pivot->next = b_start;
    b_start->prev = pivot;
    b_end->next = a_start;
    a_start->prev = b_end;
    return pivot;
}

std::shared_ptr<City> solve_tsp(const std::shared_ptr<City>& node, TspStats& stats) {
    if (node->sz <= CONQUER_SIZE || !node->left || !node->right) {
        return conquer_subtree(node, stats);
    }
    auto lc = std::move(node->left);
    auto rc = std::move(node->right);
    node->left.reset();
    node->right.reset();
    auto ring_a = solve_tsp(lc, stats);
    auto ring_b = solve_tsp(rc, stats);
    return merge_rings(node, ring_a, ring_b, stats);
}

void reverse_subchain(const std::shared_ptr<City>& b, const std::shared_ptr<City>& c) {
    auto cur = b;
    while (true) {
        auto old_next = req_city(cur->next);
        auto old_prev = req_city(cur->prev);
        cur->next = old_prev;
        cur->prev = old_next;
        if (cur == c) break;
        cur = old_next;
    }
}

void two_opt_pass(const std::shared_ptr<City>& head, int64_t n_cities, int64_t win, TspStats& stats) {
    if (n_cities < 6) return;
    int64_t eff_win = min_int(win, n_cities - 4);
    auto a = head;
    for (int64_t step = 0; step < n_cities; ++step) {
        auto b = req_city(a->next);
        int64_t dab = dist_fp(a, b);
        auto best_c = b;
        int64_t best_gain = 0;
        auto c = req_city(b->next);
        for (int64_t k = 1; k <= eff_win; ++k) {
            auto d = req_city(c->next);
            if (d == a) break;
            int64_t gain = (dab + dist_fp(c, d)) - (dist_fp(a, c) + dist_fp(b, d));
            if (gain > best_gain) {
                best_gain = gain;
                best_c = c;
            }
            c = d;
        }
        if (best_gain > 0) {
            auto d = req_city(best_c->next);
            reverse_subchain(b, best_c);
            a->next = best_c;
            best_c->prev = a;
            b->next = d;
            d->prev = b;
            stats.two_opt_swaps++;
        }
        a = req_city(a->next);
    }
}

void teardown_ring(const std::shared_ptr<City>& head) {
    if (!head) return;
    auto cur = head;
    while (cur) {
        auto nxt = cur->next;
        cur->next.reset();
        cur->prev.reset();
        cur->left.reset();
        cur->right.reset();
        if (nxt == head) break;
        cur = nxt;
    }
}

std::shared_ptr<City> replace_subtour_epoch(
    const std::shared_ptr<City>& head,
    int64_t n_cities,
    LehmerRng& rng,
    TspStats& stats
) {
    int64_t sub_len = clamp_int(n_cities / 10, 8, 128);
    if (n_cities < sub_len + 8) return head;

    int64_t offset = rng.next_mod(n_cities);
    auto before = head;
    for (int64_t i = 0; i < offset; ++i) {
        before = req_city(before->next);
    }
    auto old_start = req_city(before->next);
    auto old_end = old_start;
    int64_t sum_x = old_start->x;
    int64_t sum_y = old_start->y;
    for (int64_t j = 1; j < sub_len; ++j) {
        old_end = req_city(old_end->next);
        sum_x += old_end->x;
        sum_y += old_end->y;
    }
    auto after = req_city(old_end->next);

    old_end->next = old_start;
    old_start->prev = old_end;
    stats.cities_evicted += sub_len;

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_ring(old_start);
    old_start.reset();
    old_end.reset();

    int64_t cx = sum_x / sub_len;
    int64_t cy = sum_y / sub_len;
    int64_t half_box = 1024 + rng.next_mod(2048);
    int64_t min_x = clamp_int(cx - half_box, 0, COORD_MAX - 1);
    int64_t max_x = clamp_int(cx + half_box, min_x + 1, COORD_MAX);
    int64_t min_y = clamp_int(cy - half_box, 0, COORD_MAX - 1);
    int64_t max_y = clamp_int(cy + half_box, min_y + 1, COORD_MAX);

    auto new_tree = req_city(build_tree(sub_len, offset & 1, min_x, max_x, min_y, max_y, rng, stats));
    auto new_ring = solve_tsp(new_tree, stats);
    auto new_tail = req_city(new_ring->prev);

    before->next = new_ring;
    new_ring->prev = before;
    new_tail->next = after;
    after->prev = new_tail;
    stats.subtour_rebuilds++;
    return new_ring;
}

int64_t verify_and_hash_ring(const std::shared_ptr<City>& head, int64_t expected_n, int64_t& out_len) {
    int64_t fwd_count = 0;
    int64_t fwd_len = 0;
    int64_t chk = 71;
    auto cur = head;
    while (true) {
        auto nxt = req_city(cur->next);
        if (req_city(nxt->prev) != cur) {
            giveup("Tour ring prev/next mismatch (forward) in jolden_tsp");
        }
        if (cur->left || cur->right) {
            giveup("Stale tree pointer remaining in tour ring in jolden_tsp");
        }
        fwd_len += dist_fp(cur, nxt);
        fwd_count++;
        chk = mix_hash(chk, cur->id);
        chk = mix_hash(chk, cur->x);
        chk = mix_hash(chk, cur->y);
        cur = nxt;
        if (cur == head || fwd_count > expected_n + 2) break;
    }

    int64_t bwd_count = 0;
    int64_t bwd_len = 0;
    cur = head;
    while (true) {
        auto prv = req_city(cur->prev);
        if (req_city(prv->next) != cur) {
            giveup("Tour ring next/prev mismatch (backward) in jolden_tsp");
        }
        bwd_len += dist_fp(cur, prv);
        bwd_count++;
        cur = prv;
        if (cur == head || bwd_count > expected_n + 2) break;
    }

    if (fwd_count != expected_n || bwd_count != expected_n) {
        giveup("Tour ring node count conservation violated in jolden_tsp");
    }
    if (fwd_len != bwd_len) {
        giveup("Tour ring forward/backward length mismatch in jolden_tsp");
    }
    out_len = fwd_len;
    return chk;
}

int64_t run_once(int64_t num_cities, int64_t epochs, int64_t two_opt_passes, int64_t seed, bool do_report) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    TspStats stats;
    auto tree = req_city(build_tree(num_cities, 0, 0, COORD_MAX, 0, COORD_MAX, rng, stats));
    int64_t t1 = now_ns();

    auto tour = solve_tsp(tree, stats);
    tree.reset();

    for (int64_t ep = 0; ep < epochs; ++ep) {
        for (int64_t p = 0; p < two_opt_passes; ++p) {
            two_opt_pass(tour, num_cities, TWO_OPT_WIN, stats);
        }
        tour = replace_subtour_epoch(tour, num_cities, rng, stats);
    }

    int64_t final_len = 0;
    int64_t chk = verify_and_hash_ring(tour, num_cities, final_len);
    stats.tour_len_final = final_len;

    chk = mix_hash(chk, stats.cities_built);
    chk = mix_hash(chk, stats.cities_evicted);
    chk = mix_hash(chk, stats.conquer_calls);
    chk = mix_hash(chk, stats.merge_calls);
    chk = mix_hash(chk, stats.two_opt_swaps);
    chk = mix_hash(chk, stats.subtour_rebuilds);
    chk = mix_hash(chk, stats.tour_len_final);
    int64_t t2 = now_ns();

    teardown_ring(tour);
    tour.reset();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << num_cities << " "
                  << stats.cities_built << " "
                  << stats.cities_evicted << " "
                  << stats.conquer_calls << " "
                  << stats.merge_calls << " "
                  << stats.two_opt_swaps << " "
                  << stats.subtour_rebuilds << " "
                  << stats.tour_len_final << "\n";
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
    int64_t num_cities = clamp_int(arg_or_default(argc, argv, 3, 2047), 16, 65535);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 4, 6), 0, 50);
    int64_t two_opt_passes = clamp_int(arg_or_default(argc, argv, 5, 2), 0, 20);
    int64_t seed = arg_or_default(argc, argv, 6, 19950701);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(num_cities, epochs, two_opt_passes, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in jolden_tsp");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(num_cities, epochs, two_opt_passes, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in jolden_tsp");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << num_cities << " " << epochs << " "
              << two_opt_passes << " " << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
