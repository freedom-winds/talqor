// Unseen External Benchmark (Phase 7D Stratum 2-B, C++17 Reference): Dynamic Label Propagation Mesh
//
// Bit-for-bit parity counterpart to `label_prop_mesh.tq`.
// Uses `std::shared_ptr` across all cyclic toroidal mesh links
// (`MeshCell.links`, `MeshLink.{u,v,twin}`) with explicit manual cycle
// breaking on chord swaps, evicted dynamic cells, and final teardown so zero
// memory leaks occur.
//
// External provenance:
//   - Usha Nandini Raghavan, Reka Albert, and Soundar Kumara,
//     "Near linear time algorithm to detect community structures in large-scale
//     networks," Physical Review E, 76(3):036106, September 2007.
//     DOI: 10.1103/PhysRevE.76.036106.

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

struct MeshCell;

struct MeshLink {
    int64_t id;
    std::shared_ptr<MeshCell> u;
    std::shared_ptr<MeshCell> v;
    std::shared_ptr<MeshLink> twin;
    int64_t weight;
    bool is_chord;
    bool alive = true;

    MeshLink(int64_t id_, std::shared_ptr<MeshCell> u_, std::shared_ptr<MeshCell> v_, int64_t w_, bool chord_)
        : id(id_), u(std::move(u_)), v(std::move(v_)), weight(w_), is_chord(chord_) {}
};

struct MeshCell {
    int64_t id;
    int64_t row;
    int64_t col;
    int64_t label;
    int64_t next_label;
    bool alive = true;
    bool is_anchor;
    std::vector<std::shared_ptr<MeshLink>> links;

    MeshCell(int64_t id_, int64_t r_, int64_t c_, int64_t lbl_, bool anchor_)
        : id(id_), row(r_), col(c_), label(lbl_), next_label(lbl_), is_anchor(anchor_) {}
};

struct LpaStats {
    int64_t next_cell_id = 1;
    int64_t next_link_id = 1;
    int64_t cells_created = 0;
    int64_t cells_evicted = 0;
    int64_t links_created = 0;
    int64_t chord_swaps = 0;
    int64_t lpa_sweeps = 0;
    int64_t label_changes = 0;
    int64_t cut_weight = 0;
};

inline std::shared_ptr<MeshLink> req_link(const std::shared_ptr<MeshLink>& l) {
    if (!l) giveup("Unexpected null MeshLink pointer in label_prop_mesh");
    return l;
}

bool has_link(const std::shared_ptr<MeshCell>& u, const std::shared_ptr<MeshCell>& v) {
    for (const auto& l : u->links) {
        if (l->alive && l->v == v) return true;
    }
    return false;
}

bool add_pair_link(
    const std::shared_ptr<MeshCell>& u,
    const std::shared_ptr<MeshCell>& v,
    int64_t weight,
    bool is_chord,
    LpaStats& stats
) {
    if (u == v || !u->alive || !v->alive || has_link(u, v)) return false;
    int64_t id1 = stats.next_link_id++;
    int64_t id2 = stats.next_link_id++;
    auto l1 = std::make_shared<MeshLink>(id1, u, v, weight, is_chord);
    auto l2 = std::make_shared<MeshLink>(id2, v, u, weight, is_chord);
    l1->twin = l2;
    l2->twin = l1;
    u->links.push_back(l1);
    v->links.push_back(l2);
    stats.links_created += 2;
    return true;
}

void remove_link_from(const std::shared_ptr<MeshCell>& c, const std::shared_ptr<MeshLink>& target) {
    std::vector<std::shared_ptr<MeshLink>> next_links;
    next_links.reserve(c->links.size());
    for (const auto& l : c->links) {
        if (l != target) next_links.push_back(l);
    }
    c->links = std::move(next_links);
}

void compact_cell_links(const std::shared_ptr<MeshCell>& c) {
    std::vector<std::shared_ptr<MeshLink>> next_links;
    next_links.reserve(c->links.size());
    for (const auto& l : c->links) {
        if (l->alive && l->v->alive) next_links.push_back(l);
    }
    c->links = std::move(next_links);
}

void teardown_cells(std::vector<std::shared_ptr<MeshCell>>& cells) {
    for (auto& c : cells) {
        for (auto& l : c->links) {
            if (l->twin) {
                auto tw = l->twin;
                l->twin.reset();
                tw->twin.reset();
                tw->u.reset();
                tw->v.reset();
            }
            l->u.reset();
            l->v.reset();
        }
        c->links.clear();
    }
    cells.clear();
}

void build_torus_mesh(
    int64_t grid_side,
    std::vector<std::shared_ptr<MeshCell>>& live_cells,
    LehmerRng& rng,
    LpaStats& stats
) {
    int64_t half = grid_side / 2;
    if (half < 1) half = 1;
    live_cells.reserve(static_cast<size_t>(grid_side * grid_side));
    for (int64_t r = 0; r < grid_side; ++r) {
        for (int64_t c = 0; c < grid_side; ++c) {
            int64_t cid = stats.next_cell_id++;
            int64_t quad_label = (r / half) * 2 + (c / half);
            int64_t init_label = quad_label * 16 + (cid & 7);
            bool is_anchor = (((r * grid_side + c) % 20) >= 3);
            live_cells.push_back(std::make_shared<MeshCell>(cid, r, c, init_label, is_anchor));
            stats.cells_created++;
        }
    }

    for (int64_t r = 0; r < grid_side; ++r) {
        for (int64_t c = 0; c < grid_side; ++c) {
            const auto& u = live_cells[static_cast<size_t>(r * grid_side + c)];
            int64_t right_c = (c + 1) % grid_side;
            int64_t down_r = (r + 1) % grid_side;
            const auto& v_r = live_cells[static_cast<size_t>(r * grid_side + right_c)];
            const auto& v_d = live_cells[static_cast<size_t>(down_r * grid_side + c)];
            int64_t w_r = (u->label / 16 != v_r->label / 16) ? 1 : 2;
            int64_t w_d = (u->label / 16 != v_d->label / 16) ? 1 : 2;
            add_pair_link(u, v_r, w_r, false, stats);
            add_pair_link(u, v_d, w_d, false, stats);

            if (((r + c) % 2) == 0) {
                const auto& diag = live_cells[static_cast<size_t>(down_r * grid_side + right_c)];
                add_pair_link(u, diag, 1 + rng.next_mod(2), true, stats);
            }
        }
    }
}

void swap_chords(
    const std::vector<std::shared_ptr<MeshCell>>& live_cells,
    int64_t swaps,
    LehmerRng& rng,
    LpaStats& stats
) {
    int64_t n = static_cast<int64_t>(live_cells.size());
    if (n < 4) return;
    for (int64_t s = 0; s < swaps; ++s) {
        const auto& u = live_cells[static_cast<size_t>(rng.next_mod(n))];
        int64_t found_idx = -1;
        for (size_t i = 0; i < u->links.size(); ++i) {
            if (u->links[i]->is_chord && u->links[i]->alive) {
                found_idx = static_cast<int64_t>(i);
                break;
            }
        }
        if (found_idx < 0) continue;
        auto old_l = u->links[static_cast<size_t>(found_idx)];
        auto old_v = old_l->v;
        auto old_twin = req_link(old_l->twin);
        const auto& new_v = live_cells[static_cast<size_t>(rng.next_mod(n))];
        if (new_v == u || new_v == old_v || has_link(u, new_v)) continue;

        old_l->alive = false;
        old_twin->alive = false;
        remove_link_from(u, old_l);
        remove_link_from(old_v, old_twin);
        // Explicit manual cycle breaking for C++17 std::shared_ptr.
        old_l->twin.reset();
        old_twin->twin.reset();
        old_l->u.reset();
        old_l->v.reset();
        old_twin->u.reset();
        old_twin->v.reset();

        add_pair_link(u, new_v, 1 + rng.next_mod(3), true, stats);
        stats.chord_swaps++;
    }
}

std::vector<std::shared_ptr<MeshCell>> churn_dynamic_cells(
    std::vector<std::shared_ptr<MeshCell>>& live_cells,
    int64_t grid_side,
    int64_t churn_count,
    LehmerRng& rng,
    LpaStats& stats
) {
    if (churn_count <= 0) return std::move(live_cells);
    std::vector<size_t> dyn_idx;
    for (size_t i = 0; i < live_cells.size(); ++i) {
        if (!live_cells[i]->is_anchor) dyn_idx.push_back(i);
    }
    int64_t to_evict = min_int(churn_count, static_cast<int64_t>(dyn_idx.size()));
    int64_t evicted = 0;
    if (to_evict > 0) {
        int64_t dyn_len = static_cast<int64_t>(dyn_idx.size());
        int64_t start = rng.next_mod(dyn_len);
        for (int64_t k = 0; k < to_evict; ++k) {
            auto& victim = live_cells[dyn_idx[static_cast<size_t>((start + k) % dyn_len)]];
            if (victim->alive) {
                victim->alive = false;
                evicted++;
                stats.cells_evicted++;
            }
        }
    }

    std::vector<std::shared_ptr<MeshCell>> survivors;
    std::vector<std::shared_ptr<MeshCell>> dead_cells;
    survivors.reserve(live_cells.size());
    for (auto& c : live_cells) {
        if (c->alive) {
            compact_cell_links(c);
            survivors.push_back(std::move(c));
        } else {
            dead_cells.push_back(std::move(c));
        }
    }
    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_cells(dead_cells);

    int64_t n_surv = static_cast<int64_t>(survivors.size());
    for (int64_t k = 0; k < evicted; ++k) {
        int64_t cid = stats.next_cell_id++;
        int64_t r = rng.next_mod(grid_side);
        int64_t col = rng.next_mod(grid_side);
        auto cell = std::make_shared<MeshCell>(cid, r, col, cid & 63, false);
        stats.cells_created++;
        if (n_surv > 0) {
            int64_t deg = min_int(4, n_surv);
            for (int64_t d = 0; d < deg; ++d) {
                auto nb = survivors[static_cast<size_t>(rng.next_mod(n_surv))];
                add_pair_link(cell, nb, 1 + rng.next_mod(2), true, stats);
            }
        }
        survivors.push_back(std::move(cell));
    }
    return survivors;
}

int64_t run_lpa_sweeps(const std::vector<std::shared_ptr<MeshCell>>& live_cells, int64_t lpa_iters, LpaStats& stats) {
    int64_t total_changes = 0;
    std::vector<int64_t> vote_labels(64, 0);
    std::vector<int64_t> vote_weights(64, 0);

    for (int64_t it = 0; it < lpa_iters; ++it) {
        for (const auto& cell : live_cells) {
            if (cell->links.empty()) {
                cell->next_label = cell->label;
                continue;
            }
            size_t used = 0;
            for (const auto& l : cell->links) {
                int64_t nl = l->v->label;
                int64_t matched = -1;
                for (size_t t = 0; t < used; ++t) {
                    if (vote_labels[t] == nl) {
                        matched = static_cast<int64_t>(t);
                        break;
                    }
                }
                if (matched >= 0) {
                    vote_weights[static_cast<size_t>(matched)] += l->weight;
                } else if (used < vote_labels.size()) {
                    vote_labels[used] = nl;
                    vote_weights[used] = l->weight;
                    used++;
                }
            }

            int64_t best_label = cell->label;
            int64_t best_weight = -1;
            for (size_t t = 0; t < used; ++t) {
                int64_t w = vote_weights[t];
                int64_t lbl = vote_labels[t];
                if (w > best_weight || (w == best_weight && lbl < best_label)) {
                    best_weight = w;
                    best_label = lbl;
                }
            }
            cell->next_label = best_label;
        }

        int64_t changes = 0;
        for (const auto& cell : live_cells) {
            if (cell->next_label != cell->label) {
                cell->label = cell->next_label;
                changes++;
            }
        }
        total_changes += changes;
        stats.lpa_sweeps++;
    }
    stats.label_changes += total_changes;
    return total_changes;
}

int64_t verify_and_hash_mesh(
    const std::vector<std::shared_ptr<MeshCell>>& live_cells,
    int64_t out_counts[3],
    LpaStats& stats
) {
    int64_t total_links = 0;
    int64_t anchors_alive = 0;
    int64_t cut_sum = 0;
    int64_t h = 127;

    for (const auto& u : live_cells) {
        if (!u->alive) giveup("Dead cell in live_cells in label_prop_mesh");
        if (u->is_anchor) anchors_alive++;
        for (const auto& l : u->links) {
            auto tw = req_link(l->twin);
            if (!l->alive || !l->v->alive || l->u != u) {
                giveup("Corrupt MeshLink endpoints in label_prop_mesh");
            }
            if (tw->twin != l || tw->u != l->v || tw->v != l->u) {
                giveup("MeshLink twin symmetry violated in label_prop_mesh");
            }
            if (l->v->label != u->label) cut_sum += l->weight;
            total_links++;
        }
        h = mix_hash(h, u->id);
        h = mix_hash(h, u->label);
        h = mix_hash(h, static_cast<int64_t>(u->links.size()));
    }

    if ((total_links % 2) != 0) giveup("Odd total MeshLink count in label_prop_mesh");
    stats.cut_weight = cut_sum / 2;
    out_counts[0] = static_cast<int64_t>(live_cells.size());
    out_counts[1] = total_links;
    out_counts[2] = anchors_alive;
    return h;
}

int64_t run_once(
    int64_t grid_side,
    int64_t epochs,
    int64_t churn_per_epoch,
    int64_t chord_swaps_per_epoch,
    int64_t lpa_iters,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    LpaStats stats;
    std::vector<std::shared_ptr<MeshCell>> live_cells;
    build_torus_mesh(grid_side, live_cells, rng, stats);
    int64_t t1 = now_ns();

    int64_t chk = 97;
    for (int64_t ep = 1; ep <= epochs; ++ep) {
        live_cells = churn_dynamic_cells(live_cells, grid_side, churn_per_epoch, rng, stats);
        swap_chords(live_cells, chord_swaps_per_epoch, rng, stats);
        int64_t delta = run_lpa_sweeps(live_cells, lpa_iters, stats);
        chk = mix_hash(chk, delta + ep);
    }

    int64_t counts[3] = {0, 0, 0};
    int64_t m_hash = verify_and_hash_mesh(live_cells, counts, stats);
    chk = mix_hash(chk, m_hash);
    chk = mix_hash(chk, counts[0]);
    chk = mix_hash(chk, counts[1]);
    chk = mix_hash(chk, counts[2]);
    chk = mix_hash(chk, stats.cells_created);
    chk = mix_hash(chk, stats.cells_evicted);
    chk = mix_hash(chk, stats.links_created);
    chk = mix_hash(chk, stats.chord_swaps);
    chk = mix_hash(chk, stats.lpa_sweeps);
    chk = mix_hash(chk, stats.label_changes);
    chk = mix_hash(chk, stats.cut_weight);
    int64_t t2 = now_ns();

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_cells(live_cells);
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
                  << stats.cells_created << " "
                  << stats.cells_evicted << " "
                  << stats.links_created << " "
                  << stats.chord_swaps << " "
                  << stats.lpa_sweeps << " "
                  << stats.label_changes << " "
                  << stats.cut_weight << " "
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
    int64_t grid_side = clamp_int(arg_or_default(argc, argv, 3, 32), 3, 256);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 4, 32), 1, 200);
    int64_t churn_per_epoch = clamp_int(arg_or_default(argc, argv, 5, 12), 0, 10000);
    int64_t chord_swaps_per_epoch = clamp_int(arg_or_default(argc, argv, 6, 24), 0, 20000);
    int64_t lpa_iters = clamp_int(arg_or_default(argc, argv, 7, 4), 1, 50);
    int64_t seed = arg_or_default(argc, argv, 8, 20070901);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(grid_side, epochs, churn_per_epoch, chord_swaps_per_epoch, lpa_iters, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in label_prop_mesh");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(grid_side, epochs, churn_per_epoch, chord_swaps_per_epoch, lpa_iters, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in label_prop_mesh");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << grid_side << " " << epochs << " "
              << churn_per_epoch << " " << chord_swaps_per_epoch << " " << lpa_iters << " "
              << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
