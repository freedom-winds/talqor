// External Benchmark (Group A-2, C++17 Reference): Olden / JOlden `Perimeter`
//
// Bit-for-bit parity counterpart to `jolden_perimeter.tq`.
// Uses `std::shared_ptr` across all `QuadTreeNode` links (`nw`, `ne`, `sw`, `se`,
// and cyclic `parent`) with explicit manual cycle breaking (`teardown_quadtree`)
// on coarsening and drop so zero memory leaks occur.
//
// External provenance:
//   - Rogers, Carlisle, Reppy & Hendren, ACM TOPLAS 17(2):233-263, March 1995.
//   - Cahoon & McKinley, PACT '01, pp. 280-291, 2001 (DOI: 10.1109/PACT.2001.953309).
//   - Hanan Samet, CGIP 18(1):37-57, 1982.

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

constexpr int64_t COLOR_WHITE = 0;
constexpr int64_t COLOR_BLACK = 1;
constexpr int64_t COLOR_GREY = 2;

constexpr int64_t DIR_NORTH = 0;
constexpr int64_t DIR_EAST = 1;
constexpr int64_t DIR_SOUTH = 2;
constexpr int64_t DIR_WEST = 3;

constexpr int64_t Q_NW = 0;
constexpr int64_t Q_NE = 1;
constexpr int64_t Q_SW = 2;
constexpr int64_t Q_SE = 3;
constexpr int64_t Q_ROOT = 4;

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

struct Disk {
    int64_t cx;
    int64_t cy;
    int64_t vx;
    int64_t vy;
    int64_t radius;

    Disk(int64_t cx_, int64_t cy_, int64_t vx_, int64_t vy_, int64_t r)
        : cx(cx_), cy(cy_), vx(vx_), vy(vy_), radius(r) {}
};

struct QuadTreeNode {
    int64_t color;
    int64_t parent_type;
    int64_t level;
    int64_t x0;
    int64_t y0;
    std::shared_ptr<QuadTreeNode> parent;
    std::shared_ptr<QuadTreeNode> nw;
    std::shared_ptr<QuadTreeNode> ne;
    std::shared_ptr<QuadTreeNode> sw;
    std::shared_ptr<QuadTreeNode> se;

    QuadTreeNode(
        int64_t c,
        int64_t pt,
        std::shared_ptr<QuadTreeNode> p,
        int64_t lvl,
        int64_t x,
        int64_t y
    ) : color(c), parent_type(pt), level(lvl), x0(x), y0(y), parent(std::move(p)) {}
};

struct PerimStats {
    int64_t nodes_created = 0;
    int64_t nodes_refined = 0;
    int64_t nodes_coarsened = 0;
    int64_t pixels_flipped = 0;
    int64_t neighbor_steps = 0;
    int64_t black_leaves = 0;
    int64_t white_leaves = 0;
    int64_t grey_nodes = 0;
    int64_t last_perimeter = 0;
    int64_t black_area = 0;
    int64_t white_area = 0;
};

inline std::shared_ptr<QuadTreeNode> req_node(const std::shared_ptr<QuadTreeNode>& n) {
    if (!n) giveup("Unexpected null QuadTreeNode pointer");
    return n;
}

std::shared_ptr<QuadTreeNode> get_child(const std::shared_ptr<QuadTreeNode>& n, int64_t q) {
    if (q == Q_NW) return req_node(n->nw);
    if (q == Q_NE) return req_node(n->ne);
    if (q == Q_SW) return req_node(n->sw);
    return req_node(n->se);
}

bool is_adj(int64_t dir, int64_t q) {
    if (dir == DIR_NORTH) return q == Q_NW || q == Q_NE;
    if (dir == DIR_EAST) return q == Q_NE || q == Q_SE;
    if (dir == DIR_SOUTH) return q == Q_SW || q == Q_SE;
    return q == Q_NW || q == Q_SW;
}

int64_t reflect_quad(int64_t dir, int64_t q) {
    if (dir == DIR_NORTH || dir == DIR_SOUTH) {
        if (q == Q_NW) return Q_SW;
        if (q == Q_NE) return Q_SE;
        if (q == Q_SW) return Q_NW;
        return Q_NE;
    }
    if (q == Q_NW) return Q_NE;
    if (q == Q_NE) return Q_NW;
    if (q == Q_SW) return Q_SE;
    return Q_SW;
}

int64_t disk_box_intersect(int64_t x0, int64_t y0, int64_t size, const std::shared_ptr<Disk>& d) {
    int64_t x1 = x0 + size;
    int64_t y1 = y0 + size;

    int64_t dx_min = 0;
    if (d->cx < x0) dx_min = x0 - d->cx;
    else if (d->cx > x1) dx_min = d->cx - x1;

    int64_t dy_min = 0;
    if (d->cy < y0) dy_min = y0 - d->cy;
    else if (d->cy > y1) dy_min = d->cy - y1;

    int64_t r2 = d->radius * d->radius;
    if (dx_min * dx_min + dy_min * dy_min > r2) return 0;

    int64_t dx0 = d->cx - x0;
    if (dx0 < 0) dx0 = -dx0;
    int64_t dx1 = d->cx - x1;
    if (dx1 < 0) dx1 = -dx1;
    int64_t dx_max = dx0 > dx1 ? dx0 : dx1;

    int64_t dy0 = d->cy - y0;
    if (dy0 < 0) dy0 = -dy0;
    int64_t dy1 = d->cy - y1;
    if (dy1 < 0) dy1 = -dy1;
    int64_t dy_max = dy0 > dy1 ? dy0 : dy1;

    if (dx_max * dx_max + dy_max * dy_max <= r2) return 2;
    return 1;
}

int64_t check_union_box(
    int64_t x0,
    int64_t y0,
    int64_t size,
    const std::vector<std::shared_ptr<Disk>>& disks
) {
    bool any_partial = false;
    for (const auto& d : disks) {
        int64_t r = disk_box_intersect(x0, y0, size, d);
        if (r == 2) return 2;
        if (r == 1) any_partial = true;
    }
    return any_partial ? 1 : 0;
}

int64_t check_union_pixel(int64_t x0, int64_t y0, const std::vector<std::shared_ptr<Disk>>& disks) {
    int64_t px2 = x0 * 2 + 1;
    int64_t py2 = y0 * 2 + 1;
    for (const auto& d : disks) {
        int64_t dx = px2 - d->cx * 2;
        int64_t dy = py2 - d->cy * 2;
        int64_t r2 = d->radius * 2;
        if (dx * dx + dy * dy <= r2 * r2) return COLOR_BLACK;
    }
    return COLOR_WHITE;
}

void teardown_quadtree(const std::shared_ptr<QuadTreeNode>& node) {
    if (!node) return;
    if (node->nw) {
        teardown_quadtree(node->nw);
        node->nw.reset();
    }
    if (node->ne) {
        teardown_quadtree(node->ne);
        node->ne.reset();
    }
    if (node->sw) {
        teardown_quadtree(node->sw);
        node->sw.reset();
    }
    if (node->se) {
        teardown_quadtree(node->se);
        node->se.reset();
    }
    node->parent.reset();
}

std::shared_ptr<QuadTreeNode> make_node(
    int64_t color,
    int64_t parent_type,
    const std::shared_ptr<QuadTreeNode>& parent,
    int64_t level,
    int64_t x0,
    int64_t y0,
    PerimStats& stats
) {
    stats.nodes_created++;
    return std::make_shared<QuadTreeNode>(color, parent_type, parent, level, x0, y0);
}

std::shared_ptr<QuadTreeNode> build_subtree(
    int64_t level,
    int64_t parent_type,
    const std::shared_ptr<QuadTreeNode>& parent,
    int64_t x0,
    int64_t y0,
    const std::vector<std::shared_ptr<Disk>>& disks,
    PerimStats& stats
) {
    int64_t size = int64_t{1} << level;
    if (level == 0) {
        int64_t c = check_union_pixel(x0, y0, disks);
        return make_node(c, parent_type, parent, 0, x0, y0, stats);
    }

    int64_t inter = check_union_box(x0, y0, size, disks);
    if (inter == 2) return make_node(COLOR_BLACK, parent_type, parent, level, x0, y0, stats);
    if (inter == 0) return make_node(COLOR_WHITE, parent_type, parent, level, x0, y0, stats);

    auto node = make_node(COLOR_GREY, parent_type, parent, level, x0, y0, stats);
    int64_t half = size / 2;
    node->nw = build_subtree(level - 1, Q_NW, node, x0, y0, disks, stats);
    node->ne = build_subtree(level - 1, Q_NE, node, x0 + half, y0, disks, stats);
    node->sw = build_subtree(level - 1, Q_SW, node, x0, y0 + half, disks, stats);
    node->se = build_subtree(level - 1, Q_SE, node, x0 + half, y0 + half, disks, stats);
    return node;
}

std::shared_ptr<QuadTreeNode> update_subtree(
    const std::shared_ptr<QuadTreeNode>& node,
    const std::vector<std::shared_ptr<Disk>>& disks,
    PerimStats& stats
) {
    int64_t size = int64_t{1} << node->level;
    if (node->color == COLOR_GREY) {
        int64_t inter = check_union_box(node->x0, node->y0, size, disks);
        if (inter == 2 || inter == 0) {
            int64_t new_color = (inter == 2) ? COLOR_BLACK : COLOR_WHITE;
            auto leaf = make_node(new_color, node->parent_type, node->parent, node->level, node->x0, node->y0, stats);
            // Manual cycle breaking for detached cyclic subtree in C++17 std::shared_ptr.
            teardown_quadtree(node);
            stats.nodes_coarsened++;
            return leaf;
        }
        node->nw = update_subtree(req_node(node->nw), disks, stats);
        node->ne = update_subtree(req_node(node->ne), disks, stats);
        node->sw = update_subtree(req_node(node->sw), disks, stats);
        node->se = update_subtree(req_node(node->se), disks, stats);
        return node;
    }

    if (node->level == 0) {
        int64_t nc = check_union_pixel(node->x0, node->y0, disks);
        if (nc != node->color) {
            node->color = nc;
            stats.pixels_flipped++;
        }
        return node;
    }

    int64_t inter = check_union_box(node->x0, node->y0, size, disks);
    if (inter == 2) {
        if (node->color != COLOR_BLACK) {
            node->color = COLOR_BLACK;
            stats.pixels_flipped++;
        }
        return node;
    }
    if (inter == 0) {
        if (node->color != COLOR_WHITE) {
            node->color = COLOR_WHITE;
            stats.pixels_flipped++;
        }
        return node;
    }

    stats.nodes_refined++;
    auto parent = node->parent;
    auto replaced = build_subtree(node->level, node->parent_type, parent, node->x0, node->y0, disks, stats);
    node->parent.reset();
    return replaced;
}

std::shared_ptr<QuadTreeNode> gt_equal_adj_neighbor(
    const std::shared_ptr<QuadTreeNode>& node,
    int64_t dir,
    PerimStats& stats
) {
    std::shared_ptr<QuadTreeNode> q;
    if (node->parent) {
        stats.neighbor_steps++;
        auto par = node->parent;
        if (is_adj(dir, node->parent_type)) {
            q = gt_equal_adj_neighbor(par, dir, stats);
        } else {
            q = par;
        }
    }
    if (q) {
        if (q->color == COLOR_GREY) {
            stats.neighbor_steps++;
            return get_child(q, reflect_quad(dir, node->parent_type));
        }
        return q;
    }
    return nullptr;
}

int64_t sum_adjacent(
    const std::shared_ptr<QuadTreeNode>& p,
    int64_t q1,
    int64_t q2,
    int64_t size,
    PerimStats& stats
) {
    if (p->color == COLOR_GREY) {
        stats.neighbor_steps += 2;
        int64_t half = size / 2;
        int64_t s1 = sum_adjacent(get_child(p, q1), q1, q2, half, stats);
        int64_t s2 = sum_adjacent(get_child(p, q2), q1, q2, half, stats);
        return s1 + s2;
    }
    if (p->color == COLOR_WHITE) return size;
    return 0;
}

int64_t count_edge_contrib(
    const std::shared_ptr<QuadTreeNode>& node,
    int64_t dir,
    int64_t q1,
    int64_t q2,
    int64_t size,
    PerimStats& stats
) {
    auto nbr = gt_equal_adj_neighbor(node, dir, stats);
    if (!nbr) return size;
    if (nbr->color == COLOR_WHITE) return size;
    if (nbr->color == COLOR_GREY) return sum_adjacent(nbr, q1, q2, size, stats);
    return 0;
}

int64_t compute_perimeter(const std::shared_ptr<QuadTreeNode>& node, PerimStats& stats) {
    int64_t size = int64_t{1} << node->level;
    if (node->color == COLOR_GREY) {
        stats.grey_nodes++;
        int64_t p = compute_perimeter(req_node(node->nw), stats);
        p += compute_perimeter(req_node(node->ne), stats);
        p += compute_perimeter(req_node(node->sw), stats);
        p += compute_perimeter(req_node(node->se), stats);
        return p;
    }
    if (node->color == COLOR_WHITE) {
        stats.white_leaves++;
        stats.white_area += size * size;
        return 0;
    }

    stats.black_leaves++;
    stats.black_area += size * size;
    int64_t total = count_edge_contrib(node, DIR_NORTH, Q_SW, Q_SE, size, stats);
    total += count_edge_contrib(node, DIR_EAST, Q_NW, Q_SW, size, stats);
    total += count_edge_contrib(node, DIR_SOUTH, Q_NW, Q_NE, size, stats);
    total += count_edge_contrib(node, DIR_WEST, Q_NE, Q_SE, size, stats);
    return total;
}

int64_t verify_tree_links(
    const std::shared_ptr<QuadTreeNode>& node,
    const std::shared_ptr<QuadTreeNode>& expected_parent,
    int64_t expected_q,
    int64_t expected_level
) {
    if (node->parent != expected_parent || node->parent_type != expected_q || node->level != expected_level) {
        giveup("QuadTree parent/child symmetry violated in jolden_perimeter");
    }
    if (node->color == COLOR_GREY) {
        if (node->level <= 0) giveup("GREY node at level 0 in jolden_perimeter");
        int64_t c = 1;
        c += verify_tree_links(req_node(node->nw), node, Q_NW, expected_level - 1);
        c += verify_tree_links(req_node(node->ne), node, Q_NE, expected_level - 1);
        c += verify_tree_links(req_node(node->sw), node, Q_SW, expected_level - 1);
        c += verify_tree_links(req_node(node->se), node, Q_SE, expected_level - 1);
        return c;
    }
    return 1;
}

std::vector<std::shared_ptr<Disk>> init_disks(int64_t num_shapes, int64_t side, LehmerRng& rng) {
    std::vector<std::shared_ptr<Disk>> disks;
    disks.reserve(static_cast<size_t>(num_shapes));
    int64_t min_r = side / 12;
    if (min_r < 2) min_r = 2;
    int64_t span_r = side / 6;
    if (span_r < 2) span_r = 2;
    int64_t step_max = side / 10;
    if (step_max < 2) step_max = 2;
    for (int64_t i = 0; i < num_shapes; ++i) {
        int64_t rad = min_r + rng.next_mod(span_r);
        int64_t pad = rad;
        int64_t range = side - 2 * pad;
        if (range < 2) {
            pad = 0;
            range = side;
        }
        int64_t cx = pad + rng.next_mod(range);
        int64_t cy = pad + rng.next_mod(range);
        int64_t vx = rng.next_mod(step_max * 2 + 1) - step_max;
        int64_t vy = rng.next_mod(step_max * 2 + 1) - step_max;
        if (vx == 0 && vy == 0) vx = 1;
        disks.push_back(std::make_shared<Disk>(cx, cy, vx, vy, rad));
    }
    return disks;
}

void advance_disks(std::vector<std::shared_ptr<Disk>>& disks, int64_t side) {
    for (auto& d : disks) {
        int64_t nx = d->cx + d->vx;
        int64_t ny = d->cy + d->vy;
        if (nx < d->radius) {
            nx = d->radius;
            d->vx = -d->vx;
        } else if (nx > side - d->radius) {
            nx = side - d->radius;
            d->vx = -d->vx;
        }
        if (ny < d->radius) {
            ny = d->radius;
            d->vy = -d->vy;
        } else if (ny > side - d->radius) {
            ny = side - d->radius;
            d->vy = -d->vy;
        }
        d->cx = nx;
        d->cy = ny;
    }
}

int64_t run_once(
    int64_t max_level,
    int64_t num_shapes,
    int64_t epochs,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    int64_t side = int64_t{1} << max_level;
    LehmerRng rng(seed);
    PerimStats stats;
    auto disks = init_disks(num_shapes, side, rng);
    auto root = build_subtree(max_level, Q_ROOT, nullptr, 0, 0, disks, stats);
    int64_t t1 = now_ns();

    int64_t chk = 53;
    int64_t total_area = side * side;

    for (int64_t ep = 0; ep < epochs; ++ep) {
        stats.black_leaves = 0;
        stats.white_leaves = 0;
        stats.grey_nodes = 0;
        stats.black_area = 0;
        stats.white_area = 0;

        int64_t perim = compute_perimeter(root, stats);
        stats.last_perimeter = perim;

        if (perim < 0 || (perim % 2) != 0) giveup("Invalid perimeter parity in jolden_perimeter");
        if (stats.black_area + stats.white_area != total_area) giveup("Area conservation violated in jolden_perimeter");
        if (perim > 4 * stats.black_area) giveup("Perimeter exceeded 4 * black_area in jolden_perimeter");

        chk = mix_hash(chk, perim);
        chk = mix_hash(chk, stats.black_leaves);
        chk = mix_hash(chk, stats.white_leaves);
        chk = mix_hash(chk, stats.grey_nodes);
        chk = mix_hash(chk, stats.neighbor_steps);

        advance_disks(disks, side);
        root = update_subtree(root, disks, stats);
    }

    int64_t final_nodes = verify_tree_links(root, nullptr, Q_ROOT, max_level);
    stats.black_leaves = 0;
    stats.white_leaves = 0;
    stats.grey_nodes = 0;
    stats.black_area = 0;
    stats.white_area = 0;
    int64_t final_perim = compute_perimeter(root, stats);
    stats.last_perimeter = final_perim;
    if (final_nodes != stats.black_leaves + stats.white_leaves + stats.grey_nodes) {
        giveup("Node count mismatch in jolden_perimeter");
    }
    if (stats.black_area + stats.white_area != total_area) {
        giveup("Final area conservation violated in jolden_perimeter");
    }
    if (final_perim < 0 || (final_perim % 2) != 0 || final_perim > 4 * stats.black_area) {
        giveup("Final perimeter invariant violated in jolden_perimeter");
    }

    chk = mix_hash(chk, final_perim);
    chk = mix_hash(chk, final_nodes);
    chk = mix_hash(chk, stats.nodes_created);
    chk = mix_hash(chk, stats.nodes_refined);
    chk = mix_hash(chk, stats.nodes_coarsened);
    chk = mix_hash(chk, stats.pixels_flipped);
    chk = mix_hash(chk, stats.neighbor_steps);
    chk = mix_hash(chk, stats.black_area);
    int64_t t2 = now_ns();

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_quadtree(root);
    root.reset();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << final_nodes << " "
                  << final_perim << " "
                  << stats.nodes_created << " "
                  << stats.nodes_refined << " "
                  << stats.nodes_coarsened << " "
                  << stats.pixels_flipped << " "
                  << stats.neighbor_steps << " "
                  << stats.black_leaves << " "
                  << stats.grey_nodes << " "
                  << stats.black_area << "\n";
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
    int64_t max_level = clamp_int(arg_or_default(argc, argv, 3, 10), 4, 14);
    int64_t num_shapes = clamp_int(arg_or_default(argc, argv, 4, 4), 1, 16);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 5, 10), 1, 100);
    int64_t seed = arg_or_default(argc, argv, 6, 19950303);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(max_level, num_shapes, epochs, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in jolden_perimeter");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(max_level, num_shapes, epochs, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in jolden_perimeter");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << max_level << " " << num_shapes << " "
              << epochs << " " << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
