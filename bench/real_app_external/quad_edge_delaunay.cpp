// External Benchmark 1 (C++17 Reference): Guibas-Stolfi Topological Quad-Edge Delaunay Mesh
//
// Bit-for-bit parity counterpart to `quad_edge_delaunay.tq`.
// Ownership model parity: uses `std::shared_ptr` mirroring Talqor's single-allocation
// ARC heap objects. Because `std::shared_ptr` has no built-in cycle collector, detached
// QuadEdge 4-cycles and dropped meshes explicitly invoke `break_quad_edge_cycle()` /
// `teardown_mesh()` to prevent leaks. (This manual cycle-breaking obligation is a direct
// semantic contrast against Talqor's automatic cycle collector.)
//
// External provenance:
//   - Guibas & Stolfi, ACM TOG 4(2):74-123, 1985 (DOI: 10.1145/282918.282923).
//   - Devillers, ACM SoCG '99, pp. 181-188, 1999.
//
// Build:
//   G:\Programs\LLVM\bin\clang++.exe -O2 -flto -std=c++17 -Wall -Wextra -Werror quad_edge_delaunay.cpp -o quad_edge_cpp.exe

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
constexpr int64_t COORD_MIN = 1;
constexpr int64_t COORD_SPAN = 2047;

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

    explicit LehmerRng(int64_t s) {
        s = s % PM_IM;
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

struct Vertex {
    int64_t id;
    int64_t x;
    int64_t y;
    int64_t born_epoch;
    bool is_anchor;

    Vertex(int64_t id_, int64_t x_, int64_t y_, int64_t born_, bool anchor_)
        : id(id_), x(x_), y(y_), born_epoch(born_), is_anchor(anchor_) {}
};

struct QuadEdge {
    int64_t id;
    int64_t idx;
    std::shared_ptr<Vertex> org;
    std::shared_ptr<QuadEdge> rot;
    std::shared_ptr<QuadEdge> onext;
    int64_t stamp = 0;

    QuadEdge(int64_t id_, int64_t idx_) : id(id_), idx(idx_) {}
};

using VertPtr = std::shared_ptr<Vertex>;
using EdgePtr = std::shared_ptr<QuadEdge>;

struct SiteHandle {
    VertPtr vertex;
    bool alive = true;

    explicit SiteHandle(VertPtr v) : vertex(std::move(v)) {}
};

struct MeshStats {
    int64_t sites_inserted = 0;
    int64_t sites_deleted = 0;
    int64_t sites_skipped_dup = 0;
    int64_t sites_skipped_deg = 0;
    int64_t edges_made = 0;
    int64_t edges_deleted = 0;
    int64_t edge_flips = 0;
    int64_t ear_diags = 0;
    int64_t locate_steps = 0;
    int64_t on_edge_splits = 0;
    int64_t delaunay_checks = 0;
    int64_t delaunay_failures = 0;
};

struct Mesh {
    EdgePtr start_edge;
    int64_t next_edge_id = 1;
    int64_t next_vertex_id = 3;
    int64_t visit_stamp = 1;
    MeshStats& stats;
    VertPtr super_a;
    VertPtr super_b;
    VertPtr super_c;

    Mesh(MeshStats& s, VertPtr a, VertPtr b, VertPtr c)
        : stats(s), super_a(std::move(a)), super_b(std::move(b)), super_c(std::move(c)) {}
};

inline EdgePtr req_edge(const EdgePtr& e) {
    if (!e) giveup("Unexpected null QuadEdge pointer");
    return e;
}

inline VertPtr req_vert(const VertPtr& v) {
    if (!v) giveup("Unexpected null Vertex pointer");
    return v;
}

inline EdgePtr qe_rot(const EdgePtr& e) { return req_edge(e->rot); }
inline EdgePtr qe_sym(const EdgePtr& e) { return qe_rot(qe_rot(e)); }
inline EdgePtr qe_inv_rot(const EdgePtr& e) { return qe_rot(qe_sym(e)); }
inline EdgePtr qe_onext(const EdgePtr& e) { return req_edge(e->onext); }
inline EdgePtr qe_oprev(const EdgePtr& e) { return qe_rot(qe_onext(qe_rot(e))); }
inline EdgePtr qe_lnext(const EdgePtr& e) { return qe_rot(qe_onext(qe_inv_rot(e))); }
inline EdgePtr qe_lprev(const EdgePtr& e) { return qe_sym(qe_onext(e)); }
inline EdgePtr qe_dprev(const EdgePtr& e) { return qe_inv_rot(qe_onext(qe_inv_rot(e))); }
inline VertPtr qe_org(const EdgePtr& e) { return req_vert(e->org); }
inline VertPtr qe_dest(const EdgePtr& e) { return req_vert(qe_sym(e)->org); }

inline void qe_set_end_points(const EdgePtr& e, const VertPtr& o, const VertPtr& d) {
    e->org = o;
    qe_sym(e)->org = d;
}

inline EdgePtr qe_primal(const EdgePtr& e) {
    if (e->idx == 0) return e;
    if (e->idx == 2) return qe_sym(e);
    giveup("Expected primal edge (idx 0 or 2)");
    return e;
}

EdgePtr make_edge(Mesh& mesh) {
    int64_t eid = mesh.next_edge_id++;
    EdgePtr q0 = std::make_shared<QuadEdge>(eid, 0);
    EdgePtr q1 = std::make_shared<QuadEdge>(eid, 1);
    EdgePtr q2 = std::make_shared<QuadEdge>(eid, 2);
    EdgePtr q3 = std::make_shared<QuadEdge>(eid, 3);

    q0->rot = q1;
    q1->rot = q2;
    q2->rot = q3;
    q3->rot = q0;

    q0->onext = q0;
    q2->onext = q2;
    q1->onext = q3;
    q3->onext = q1;

    mesh.stats.edges_made++;
    return q0;
}

void break_quad_edge_cycle(const EdgePtr& e) {
    EdgePtr q0 = e;
    EdgePtr q1 = q0->rot;
    EdgePtr q2 = q1 ? q1->rot : nullptr;
    EdgePtr q3 = q2 ? q2->rot : nullptr;
    if (q0) { q0->rot.reset(); q0->onext.reset(); q0->org.reset(); }
    if (q1) { q1->rot.reset(); q1->onext.reset(); q1->org.reset(); }
    if (q2) { q2->rot.reset(); q2->onext.reset(); q2->org.reset(); }
    if (q3) { q3->rot.reset(); q3->onext.reset(); q3->org.reset(); }
}

void splice(const EdgePtr& a, const EdgePtr& b) {
    EdgePtr alpha = qe_rot(qe_onext(a));
    EdgePtr beta = qe_rot(qe_onext(b));

    EdgePtr t1 = qe_onext(b);
    EdgePtr t2 = qe_onext(a);
    EdgePtr t3 = qe_onext(beta);
    EdgePtr t4 = qe_onext(alpha);

    a->onext = t1;
    b->onext = t2;
    alpha->onext = t3;
    beta->onext = t4;
}

EdgePtr connect_edges(Mesh& mesh, const EdgePtr& a, const EdgePtr& b) {
    EdgePtr e = make_edge(mesh);
    splice(e, qe_lnext(a));
    splice(qe_sym(e), b);
    qe_set_end_points(e, qe_dest(a), qe_org(b));
    return e;
}

void delete_edge(Mesh& mesh, const EdgePtr& e) {
    splice(e, qe_oprev(e));
    splice(qe_sym(e), qe_oprev(qe_sym(e)));
    // Manual cycle breaking required in C++17 std::shared_ptr to avoid leaking the 4-cycle.
    break_quad_edge_cycle(e);
    mesh.stats.edges_deleted++;
}

void swap_edge(Mesh& mesh, const EdgePtr& e) {
    EdgePtr a = qe_oprev(e);
    EdgePtr b = qe_oprev(qe_sym(e));
    splice(e, a);
    splice(qe_sym(e), b);
    splice(e, qe_lnext(a));
    splice(qe_sym(e), qe_lnext(b));
    qe_set_end_points(e, qe_dest(a), qe_dest(b));
    mesh.stats.edge_flips++;
}

inline int64_t tri_area2(const VertPtr& a, const VertPtr& b, const VertPtr& c) {
    return (b->x - a->x) * (c->y - a->y) - (b->y - a->y) * (c->x - a->x);
}

inline bool is_ccw(const VertPtr& a, const VertPtr& b, const VertPtr& c) {
    return tri_area2(a, b, c) > 0;
}

inline bool right_of(const VertPtr& x, const EdgePtr& e) {
    return is_ccw(x, qe_dest(e), qe_org(e));
}

inline bool same_pos(const VertPtr& a, const VertPtr& b) {
    return a->x == b->x && a->y == b->y;
}

bool in_circle(const VertPtr& a, const VertPtr& b, const VertPtr& c, const VertPtr& d) {
    int64_t adx = a->x - d->x;
    int64_t ady = a->y - d->y;
    int64_t bdx = b->x - d->x;
    int64_t bdy = b->y - d->y;
    int64_t cdx = c->x - d->x;
    int64_t cdy = c->y - d->y;

    int64_t alift = adx * adx + ady * ady;
    int64_t blift = bdx * bdx + bdy * bdy;
    int64_t clift = cdx * cdx + cdy * cdy;

    int64_t det = adx * (bdy * clift - blift * cdy)
        - ady * (bdx * clift - blift * cdx)
        + alift * (bdx * cdy - bdy * cdx);
    return det > 0;
}

bool on_edge_segment(const VertPtr& p, const EdgePtr& e) {
    VertPtr a = qe_org(e);
    VertPtr b = qe_dest(e);
    if (tri_area2(a, b, p) != 0) return false;
    int64_t min_x = (a->x < b->x) ? a->x : b->x;
    int64_t max_x = (a->x > b->x) ? a->x : b->x;
    int64_t min_y = (a->y < b->y) ? a->y : b->y;
    int64_t max_y = (a->y > b->y) ? a->y : b->y;
    return p->x >= min_x && p->x <= max_x && p->y >= min_y && p->y <= max_y;
}

inline bool is_super_vertex(const VertPtr& v) { return v->id < 3; }
inline bool is_super_edge(const EdgePtr& e) {
    return is_super_vertex(qe_org(e)) && is_super_vertex(qe_dest(e));
}

Mesh create_mesh(MeshStats& stats) {
    VertPtr sa = std::make_shared<Vertex>(0, -3000, -2000, 0, true);
    VertPtr sb = std::make_shared<Vertex>(1, 5048, -2000, 0, true);
    VertPtr sc = std::make_shared<Vertex>(2, 1024, 6048, 0, true);
    Mesh mesh(stats, sa, sb, sc);

    EdgePtr ea = make_edge(mesh);
    qe_set_end_points(ea, sa, sb);

    EdgePtr eb = make_edge(mesh);
    splice(qe_sym(ea), eb);
    qe_set_end_points(eb, sb, sc);

    (void)connect_edges(mesh, eb, ea);
    mesh.start_edge = ea;
    return mesh;
}

EdgePtr locate_point(Mesh& mesh, const VertPtr& p) {
    EdgePtr e = req_edge(mesh.start_edge);
    int64_t limit = mesh.stats.edges_made + 16;
    int64_t steps = 0;
    while (steps < limit) {
        steps++;
        if (same_pos(p, qe_org(e)) || same_pos(p, qe_dest(e))) {
            mesh.stats.locate_steps += steps;
            return e;
        } else if (right_of(p, e)) {
            e = qe_sym(e);
        } else if (!right_of(p, qe_onext(e))) {
            e = qe_onext(e);
        } else if (!right_of(p, qe_dprev(e))) {
            e = qe_dprev(e);
        } else {
            mesh.stats.locate_steps += steps;
            return e;
        }
    }
    giveup("QuadEdge locate exceeded step limit");
    return e;
}

std::shared_ptr<SiteHandle> insert_site(Mesh& mesh, int64_t x, int64_t y, int64_t epoch, bool is_anchor) {
    int64_t vid = mesh.next_vertex_id;
    VertPtr probe = std::make_shared<Vertex>(vid, x, y, epoch, is_anchor);
    EdgePtr e = locate_point(mesh, probe);

    if (same_pos(probe, qe_org(e)) || same_pos(probe, qe_dest(e))) {
        mesh.stats.sites_skipped_dup++;
        return nullptr;
    }

    if (on_edge_segment(probe, e)) {
        if (is_super_edge(e)) {
            giveup("Inserted point landed on super-triangle boundary");
        }
        EdgePtr t = qe_oprev(e);
        delete_edge(mesh, e);
        e = t;
        mesh.stats.on_edge_splits++;
    }

    mesh.next_vertex_id++;
    VertPtr v = probe;

    EdgePtr base = make_edge(mesh);
    qe_set_end_points(base, qe_org(e), v);
    splice(base, e);
    EdgePtr start_e = base;

    int64_t guard = 0;
    while (true) {
        guard++;
        if (guard > 64) giveup("Enclosing face spoke loop exceeded guard");
        base = connect_edges(mesh, e, qe_sym(base));
        e = qe_oprev(base);
        if (qe_lnext(e) == start_e) break;
    }

    EdgePtr handle_edge = qe_sym(start_e);

    int64_t flip_guard = 0;
    int64_t flip_limit = (mesh.stats.edges_made + 16) * 4;
    while (true) {
        flip_guard++;
        if (flip_guard > flip_limit) giveup("Edge flip loop exceeded guard");
        EdgePtr t = qe_oprev(e);
        if (right_of(qe_dest(t), e) && in_circle(qe_org(e), qe_dest(t), qe_dest(e), v)) {
            swap_edge(mesh, e);
            e = qe_oprev(e);
        } else if (qe_onext(e) == start_e) {
            break;
        } else {
            e = qe_lprev(qe_onext(e));
        }
    }

    mesh.start_edge = handle_edge;
    mesh.stats.sites_inserted++;
    return std::make_shared<SiteHandle>(v);
}

bool delete_site(Mesh& mesh, const std::shared_ptr<SiteHandle>& handle) {
    if (!handle->alive) return false;
    VertPtr v = handle->vertex;
    if (is_super_vertex(v)) return false;

    // Always locate a live outgoing spoke from v so deleted QuadEdge 4-cycles
    // are never retained by SiteHandle.
    EdgePtr loc = locate_point(mesh, v);
    EdgePtr spoke = loc;
    if (same_pos(qe_org(loc), v)) {
        spoke = loc;
    } else if (same_pos(qe_dest(loc), v)) {
        spoke = qe_sym(loc);
    } else {
        mesh.stats.sites_skipped_deg++;
        return false;
    }

    std::vector<EdgePtr> spokes;
    std::vector<EdgePtr> boundary;
    std::vector<VertPtr> verts;

    EdgePtr cur = spoke;
    int64_t deg = 0;
    while (true) {
        deg++;
        if (deg > 256) {
            mesh.stats.sites_skipped_deg++;
            return false;
        }
        spokes.push_back(cur);
        EdgePtr b_edge = qe_lnext(cur);
        boundary.push_back(b_edge);
        verts.push_back(qe_org(b_edge));
        cur = qe_onext(cur);
        if (cur == spoke) break;
    }

    if (deg < 3) giveup("Vertex degree < 3 inside triangulated super-triangle");

    for (int64_t i = 0; i < deg; ++i) {
        int64_t nxt = (i + 1) % deg;
        if (!same_pos(qe_dest(boundary[static_cast<size_t>(i)]), verts[static_cast<size_t>(nxt)])) {
            giveup("Star boundary cycle mismatch prior to DeleteEdge");
        }
    }

    for (int64_t i = 0; i < deg; ++i) {
        delete_edge(mesh, spokes[static_cast<size_t>(i)]);
    }
    mesh.start_edge = boundary[0];
    handle->alive = false;

    int64_t m = deg;
    while (m > 3) {
        int64_t ear = -1;
        for (int64_t i = 0; i < m; ++i) {
            int64_t prev_i = (i + m - 1) % m;
            int64_t next_i = (i + 1) % m;
            const VertPtr& a = verts[static_cast<size_t>(prev_i)];
            const VertPtr& b = verts[static_cast<size_t>(i)];
            const VertPtr& c = verts[static_cast<size_t>(next_i)];
            if (!is_ccw(a, b, c)) continue;
            bool valid = true;
            for (int64_t j = 0; j < m; ++j) {
                if (j == prev_i || j == i || j == next_i) continue;
                if (in_circle(a, b, c, verts[static_cast<size_t>(j)])) {
                    valid = false;
                    break;
                }
            }
            if (valid) {
                ear = i;
                break;
            }
        }

        if (ear < 0) {
            for (int64_t i = 0; i < m; ++i) {
                int64_t prev_i = (i + m - 1) % m;
                int64_t next_i = (i + 1) % m;
                const VertPtr& a = verts[static_cast<size_t>(prev_i)];
                const VertPtr& b = verts[static_cast<size_t>(i)];
                const VertPtr& c = verts[static_cast<size_t>(next_i)];
                if (!is_ccw(a, b, c)) continue;
                bool ok_tri = true;
                for (int64_t j = 0; j < m; ++j) {
                    if (j == prev_i || j == i || j == next_i) continue;
                    const VertPtr& q = verts[static_cast<size_t>(j)];
                    if (tri_area2(a, b, q) >= 0 && tri_area2(b, c, q) >= 0 && tri_area2(c, a, q) >= 0) {
                        ok_tri = false;
                        break;
                    }
                }
                if (ok_tri) {
                    ear = i;
                    break;
                }
            }
        }

        if (ear < 0) giveup("Failed to find valid ear in star cavity retriangulation");

        int64_t prev_i = (ear + m - 1) % m;
        EdgePtr p_prev = boundary[static_cast<size_t>(prev_i)];
        EdgePtr p_cur = boundary[static_cast<size_t>(ear)];
        EdgePtr diag = connect_edges(mesh, p_cur, p_prev);
        EdgePtr new_hole_edge = qe_sym(diag);
        mesh.stats.ear_diags++;

        std::vector<EdgePtr> next_boundary;
        std::vector<VertPtr> next_verts;
        next_boundary.reserve(static_cast<size_t>(m - 1));
        next_verts.reserve(static_cast<size_t>(m - 1));
        for (int64_t i = 0; i < m; ++i) {
            if (i == ear) {
                continue;
            } else if (i == prev_i) {
                next_boundary.push_back(new_hole_edge);
                next_verts.push_back(verts[static_cast<size_t>(i)]);
            } else {
                next_boundary.push_back(boundary[static_cast<size_t>(i)]);
                next_verts.push_back(verts[static_cast<size_t>(i)]);
            }
        }
        boundary = std::move(next_boundary);
        verts = std::move(next_verts);
        m--;
    }

    mesh.start_edge = boundary[0];
    mesh.stats.sites_deleted++;
    return true;
}

int64_t collect_mesh_summary(Mesh& mesh, bool verify_exact, int64_t out_summary[4]) {
    int64_t stamp = mesh.visit_stamp + 1;
    mesh.visit_stamp = stamp;

    EdgePtr start = qe_primal(req_edge(mesh.start_edge));
    start->stamp = stamp;
    std::vector<EdgePtr> queue;
    queue.push_back(start);
    size_t qi = 0;

    int64_t edge_count = 0;
    int64_t vert_sum = 0;
    int64_t tri_count = 0;
    int64_t geom_hash = 17;
    bool rot_ok = true;

    while (qi < queue.size()) {
        EdgePtr e = queue[qi++];
        edge_count++;

        EdgePtr r1 = qe_rot(e);
        EdgePtr r2 = qe_rot(r1);
        EdgePtr r3 = qe_rot(r2);
        EdgePtr r4 = qe_rot(r3);
        if (r4 != e) rot_ok = false;

        VertPtr o = qe_org(e);
        VertPtr d = qe_dest(e);
        vert_sum = (vert_sum + o->id + d->id) & MASK30;
        geom_hash = mix_hash(geom_hash, (o->x * 4096 + o->y) & MASK30);
        geom_hash = mix_hash(geom_hash, (d->x * 4096 + d->y) & MASK30);

        EdgePtr l1 = qe_lnext(e);
        EdgePtr l2 = qe_lnext(l1);
        if (!is_super_edge(e) && verify_exact) {
            VertPtr c_left = qe_dest(l1);
            EdgePtr r_prev = qe_oprev(e);
            VertPtr c_right = qe_dest(r_prev);
            if (is_ccw(o, d, c_left) && right_of(c_right, e)) {
                mesh.stats.delaunay_checks++;
                if (in_circle(o, d, c_left, c_right)) {
                    mesh.stats.delaunay_failures++;
                }
            }
        }
        if (qe_lnext(l2) == e) tri_count++;
        EdgePtr sl1 = qe_lnext(r2);
        EdgePtr sl2 = qe_lnext(sl1);
        if (qe_lnext(sl2) == r2) tri_count++;

        EdgePtr n1 = qe_primal(qe_onext(e));
        if (n1->stamp != stamp) {
            n1->stamp = stamp;
            queue.push_back(n1);
        }
        EdgePtr n2 = qe_primal(qe_oprev(e));
        if (n2->stamp != stamp) {
            n2->stamp = stamp;
            queue.push_back(n2);
        }
        EdgePtr n3 = qe_primal(qe_onext(r2));
        if (n3->stamp != stamp) {
            n3->stamp = stamp;
            queue.push_back(n3);
        }
        EdgePtr n4 = qe_primal(qe_oprev(r2));
        if (n4->stamp != stamp) {
            n4->stamp = stamp;
            queue.push_back(n4);
        }
    }

    if (!rot_ok) giveup("QuadEdge rot^4 identity invariant violated");

    int64_t live_faces = tri_count / 3;
    out_summary[0] = edge_count;
    out_summary[1] = live_faces;
    out_summary[2] = vert_sum;
    out_summary[3] = geom_hash;
    return geom_hash;
}

void teardown_mesh(Mesh& mesh) {
    if (!mesh.start_edge) return;
    int64_t stamp = mesh.visit_stamp + 1;
    mesh.visit_stamp = stamp;

    EdgePtr start = qe_primal(mesh.start_edge);
    start->stamp = stamp;
    std::vector<EdgePtr> stack;
    std::vector<EdgePtr> all_edges;
    stack.push_back(start);

    while (!stack.empty()) {
        EdgePtr e = std::move(stack.back());
        stack.pop_back();
        all_edges.push_back(e);
        EdgePtr r2 = qe_sym(e);
        EdgePtr neighbors[4] = {
            qe_primal(qe_onext(e)),
            qe_primal(qe_oprev(e)),
            qe_primal(qe_onext(r2)),
            qe_primal(qe_oprev(r2)),
        };
        for (const EdgePtr& nb : neighbors) {
            if (nb->stamp != stamp) {
                nb->stamp = stamp;
                stack.push_back(nb);
            }
        }
    }

    for (const EdgePtr& e : all_edges) {
        break_quad_edge_cycle(e);
    }
    mesh.start_edge.reset();
}

void next_unique_coord(LehmerRng& rng, int64_t xy[2]) {
    xy[0] = COORD_MIN + rng.next_mod(COORD_SPAN);
    xy[1] = COORD_MIN + rng.next_mod(COORD_SPAN);
}

int64_t run_once(
    int64_t initial_sites,
    int64_t batch_sites,
    int64_t survival_pct,
    int64_t epochs,
    bool verify_exact,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(19850401);
    MeshStats stats;
    Mesh mesh = create_mesh(stats);

    std::vector<std::shared_ptr<SiteHandle>> anchors;
    std::vector<std::shared_ptr<SiteHandle>> dynamic_pool;
    int64_t xy[2] = {0, 0};

    int64_t anchor_count = initial_sites / 4;
    if (anchor_count < 16) anchor_count = 16;
    int64_t dyn_init = initial_sites - anchor_count;
    if (dyn_init < 0) dyn_init = 0;

    for (int64_t i = 0; i < anchor_count; ++i) {
        next_unique_coord(rng, xy);
        auto h = insert_site(mesh, xy[0], xy[1], 0, true);
        if (h) anchors.push_back(std::move(h));
    }
    for (int64_t i = 0; i < dyn_init; ++i) {
        next_unique_coord(rng, xy);
        auto h = insert_site(mesh, xy[0], xy[1], 0, false);
        if (h) dynamic_pool.push_back(std::move(h));
    }
    int64_t t1 = now_ns();

    int64_t chk = 31;
    int64_t summary[4] = {0, 0, 0, 0};

    for (int64_t ep = 1; ep <= epochs; ++ep) {
        for (int64_t b = 0; b < batch_sites; ++b) {
            next_unique_coord(rng, xy);
            auto h = insert_site(mesh, xy[0], xy[1], ep, false);
            if (h) dynamic_pool.push_back(std::move(h));
        }

        std::vector<std::shared_ptr<SiteHandle>> kept;
        kept.reserve(dynamic_pool.size());
        int64_t target_keep = (static_cast<int64_t>(dynamic_pool.size()) * survival_pct) / 100;
        int64_t del_prob = 100 - survival_pct;
        int64_t pool_len = static_cast<int64_t>(dynamic_pool.size());
        for (int64_t i = 0; i < pool_len; ++i) {
            const auto& h = dynamic_pool[static_cast<size_t>(i)];
            int64_t roll = rng.next_mod(100);
            if (roll < del_prob && static_cast<int64_t>(kept.size()) + (pool_len - i - 1) >= target_keep) {
                bool ok = delete_site(mesh, h);
                if (!ok && h->alive) kept.push_back(h);
            } else {
                kept.push_back(h);
            }
        }
        dynamic_pool = std::move(kept);

        int64_t ep_hash = collect_mesh_summary(mesh, verify_exact, summary);
        chk = mix_hash(chk, ep_hash);
        chk = mix_hash(chk, summary[0]);
        chk = mix_hash(chk, summary[1]);
        chk = mix_hash(chk, static_cast<int64_t>(dynamic_pool.size()));
    }

    int64_t final_hash = collect_mesh_summary(mesh, verify_exact, summary);
    int64_t live_verts = 3 + static_cast<int64_t>(anchors.size()) + static_cast<int64_t>(dynamic_pool.size());
    int64_t live_edges = summary[0];
    int64_t live_faces = summary[1];

    if (live_verts - live_edges + live_faces != 2) {
        giveup("Euler formula V - E + F == 2 violated");
    }
    if (verify_exact && stats.delaunay_failures != 0) {
        giveup("Exact Delaunay empty-circumcircle invariant violated");
    }

    chk = mix_hash(chk, final_hash);
    chk = mix_hash(chk, live_verts);
    chk = mix_hash(chk, live_edges);
    chk = mix_hash(chk, live_faces);
    chk = mix_hash(chk, stats.sites_inserted);
    chk = mix_hash(chk, stats.sites_deleted);
    chk = mix_hash(chk, stats.edge_flips);
    chk = mix_hash(chk, stats.ear_diags);
    chk = mix_hash(chk, stats.edges_made);
    chk = mix_hash(chk, stats.edges_deleted);
    int64_t t2 = now_ns();

    // Explicit manual cycle-breaking teardown for C++17 std::shared_ptr.
    anchors.clear();
    dynamic_pool.clear();
    teardown_mesh(mesh);
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << live_verts << " "
                  << live_edges << " "
                  << live_faces << " "
                  << stats.sites_inserted << " "
                  << stats.sites_deleted << " "
                  << stats.edges_made << " "
                  << stats.edges_deleted << " "
                  << stats.edge_flips << " "
                  << stats.ear_diags << " "
                  << stats.sites_skipped_dup << " "
                  << stats.on_edge_splits << " "
                  << stats.delaunay_checks << "\n";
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
    int64_t initial_sites = clamp_int(arg_or_default(argc, argv, 3, 600), 16, 50000);
    int64_t batch_sites = clamp_int(arg_or_default(argc, argv, 4, 250), 0, 20000);
    int64_t survival_pct = clamp_int(arg_or_default(argc, argv, 5, 50), 0, 100);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 6, 6), 1, 50);
    int64_t verify_flag = clamp_int(arg_or_default(argc, argv, 7, 0), 0, 1);
    bool verify_exact = (verify_flag != 0);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(initial_sites, batch_sites, survival_pct, epochs, verify_exact, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in quad_edge_delaunay");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(initial_sites, batch_sites, survival_pct, epochs, verify_exact, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in quad_edge_delaunay");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << initial_sites << " " << batch_sites << " "
              << survival_pct << " " << epochs << " " << ref_chk << " verified=true\n";
    return 0;
}
