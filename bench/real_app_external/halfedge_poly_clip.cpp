// Unseen External Benchmark (Phase 7D Stratum 3-B, C++17 Reference): Doubly-Linked Half-Edge Polygon Clipper
//
// Bit-for-bit parity counterpart to `halfedge_poly_clip.tq`.
// Uses `std::shared_ptr` across all cyclic DCEL links (`HEFace.outer`,
// `HEVertex.edge`, `HalfEdge.{origin,face,next,prev,twin}`) and transient
// `WalkHandle` wrappers, with explicit manual cycle breaking on retired faces
// and final teardown so zero memory leaks occur.
//
// External provenance:
//   - Kevin Weiler, "Edge-Based Data Structures for Solid Modeling in
//     Curved-Surface Environments," IEEE Computer Graphics and Applications,
//     5(1):21-40, January 1985. DOI: 10.1109/MCG.1985.276271.
//   - Ivan E. Sutherland and Gary W. Hodgman, "Reentrant Polygon Clipping,"
//     Communications of the ACM, 17(1):32-42, January 1974.
//     DOI: 10.1145/360767.360802.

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
constexpr int64_t COORD_MAX = 16384;
constexpr int64_t MIN_AREA2 = 128;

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

struct HalfEdge;

struct HEVertex {
    int64_t id;
    int64_t x;
    int64_t y;
    std::shared_ptr<HalfEdge> edge;

    HEVertex(int64_t id_, int64_t x_, int64_t y_) : id(id_), x(x_), y(y_) {}
};

struct HEFace {
    int64_t id;
    std::shared_ptr<HalfEdge> outer;
    int64_t area2;
    bool alive = true;
    int64_t epoch_born;

    HEFace(int64_t id_, int64_t a2_, int64_t ep_) : id(id_), area2(a2_), epoch_born(ep_) {}
};

struct HalfEdge {
    int64_t id;
    std::shared_ptr<HEVertex> origin;
    std::shared_ptr<HEFace> face;
    std::shared_ptr<HalfEdge> next;
    std::shared_ptr<HalfEdge> prev;
    std::shared_ptr<HalfEdge> twin;

    HalfEdge(int64_t id_, std::shared_ptr<HEVertex> orig_, std::shared_ptr<HEFace> f_)
        : id(id_), origin(std::move(orig_)), face(std::move(f_)) {}
};

struct WalkHandle {
    std::shared_ptr<HalfEdge> edge;
    std::shared_ptr<HEVertex> vert;
    std::shared_ptr<HEFace> face;
    int64_t step;

    WalkHandle(std::shared_ptr<HalfEdge> e, std::shared_ptr<HEVertex> v, std::shared_ptr<HEFace> f, int64_t st)
        : edge(std::move(e)), vert(std::move(v)), face(std::move(f)), step(st) {}
};

struct ClipStats {
    int64_t next_vid = 1;
    int64_t next_fid = 1;
    int64_t next_eid = 1;
    int64_t faces_created = 0;
    int64_t faces_retired = 0;
    int64_t splits_attempted = 0;
    int64_t splits_succeeded = 0;
    int64_t walks_done = 0;
    int64_t edge_steps = 0;
    int64_t pip_inside = 0;
    int64_t walk_acc = 0;
};

inline std::shared_ptr<HalfEdge> req_he(const std::shared_ptr<HalfEdge>& e) {
    if (!e) giveup("Unexpected null HalfEdge pointer in halfedge_poly_clip");
    return e;
}

void teardown_face(const std::shared_ptr<HEFace>& f) {
    if (!f || !f->outer) return;
    std::vector<std::shared_ptr<HalfEdge>> edges;
    auto start = f->outer;
    auto cur = start;
    int64_t guard = 0;
    while (cur && guard < 128) {
        edges.push_back(cur);
        cur = cur->next;
        guard++;
        if (cur == start) break;
    }
    f->outer.reset();
    for (auto& e : edges) {
        if (e->twin) {
            auto tw = e->twin;
            if (tw->face) tw->face->outer.reset();
            tw->next.reset();
            tw->prev.reset();
            tw->twin.reset();
            if (tw->origin) tw->origin->edge.reset();
            tw->origin.reset();
            tw->face.reset();
        }
        e->next.reset();
        e->prev.reset();
        e->twin.reset();
        if (e->origin) e->origin->edge.reset();
        e->origin.reset();
        e->face.reset();
    }
}

int64_t compute_area2(const std::vector<int64_t>& xs, const std::vector<int64_t>& ys) {
    size_t n = xs.size();
    if (n < 3) return 0;
    int64_t s = 0;
    for (size_t i = 0; i < n; ++i) {
        size_t j = (i + 1) % n;
        s += xs[i] * ys[j] - xs[j] * ys[i];
    }
    return s;
}

std::shared_ptr<HEFace> build_dcel_polygon(
    const std::vector<int64_t>& xs,
    const std::vector<int64_t>& ys,
    int64_t epoch,
    ClipStats& stats
) {
    size_t n = xs.size();
    if (n < 3) return nullptr;
    int64_t area2 = compute_area2(xs, ys);
    if (area2 < MIN_AREA2) return nullptr;

    int64_t fid_in = stats.next_fid++;
    int64_t fid_out = stats.next_fid++;
    auto f_in = std::make_shared<HEFace>(fid_in, area2, epoch);
    auto f_out = std::make_shared<HEFace>(fid_out, -area2, epoch);

    std::vector<std::shared_ptr<HEVertex>> verts;
    std::vector<std::shared_ptr<HalfEdge>> inner;
    std::vector<std::shared_ptr<HalfEdge>> outer;
    verts.reserve(n);
    inner.reserve(n);
    outer.reserve(n);

    for (size_t i = 0; i < n; ++i) {
        int64_t vid = stats.next_vid++;
        verts.push_back(std::make_shared<HEVertex>(vid, xs[i], ys[i]));
    }
    for (size_t i = 0; i < n; ++i) {
        size_t next_i = (i + 1) % n;
        int64_t e1_id = stats.next_eid++;
        int64_t e2_id = stats.next_eid++;
        auto e_in = std::make_shared<HalfEdge>(e1_id, verts[i], f_in);
        auto e_out = std::make_shared<HalfEdge>(e2_id, verts[next_i], f_out);
        e_in->twin = e_out;
        e_out->twin = e_in;
        verts[i]->edge = e_in;
        inner.push_back(std::move(e_in));
        outer.push_back(std::move(e_out));
    }
    for (size_t i = 0; i < n; ++i) {
        size_t nxt = (i + 1) % n;
        size_t prv = (i + n - 1) % n;
        inner[i]->next = inner[nxt];
        inner[i]->prev = inner[prv];
        outer[i]->next = outer[prv];
        outer[i]->prev = outer[nxt];
    }
    f_in->outer = inner[0];
    f_out->outer = outer[0];
    stats.faces_created++;
    return f_in;
}

void append_unique_pt(std::vector<int64_t>& out_x, std::vector<int64_t>& out_y, int64_t x, int64_t y) {
    int64_t cx = clamp_int(x, 0, COORD_MAX);
    int64_t cy = clamp_int(y, 0, COORD_MAX);
    if (!out_x.empty() && out_x.back() == cx && out_y.back() == cy) return;
    out_x.push_back(cx);
    out_y.push_back(cy);
}

std::vector<int64_t> clip_halfplane_clean(
    const std::vector<int64_t>& xs,
    const std::vector<int64_t>& ys,
    int64_t nx,
    int64_t ny,
    int64_t c
) {
    std::vector<int64_t> raw_x;
    std::vector<int64_t> raw_y;
    size_t n = xs.size();
    for (size_t i = 0; i < n; ++i) {
        size_t j = (i + 1) % n;
        int64_t x1 = xs[i];
        int64_t y1 = ys[i];
        int64_t x2 = xs[j];
        int64_t y2 = ys[j];
        int64_t d1 = nx * x1 + ny * y1 - c;
        int64_t d2 = nx * x2 + ny * y2 - c;
        bool in1 = (d1 >= 0);
        bool in2 = (d2 >= 0);

        if (in1 && in2) {
            append_unique_pt(raw_x, raw_y, x2, y2);
        } else if (in1 && !in2) {
            int64_t denom = d1 - d2;
            int64_t ix = x1 + ((x2 - x1) * d1) / denom;
            int64_t iy = y1 + ((y2 - y1) * d1) / denom;
            append_unique_pt(raw_x, raw_y, ix, iy);
        } else if (!in1 && in2) {
            int64_t denom = d1 - d2;
            int64_t ix = x1 + ((x2 - x1) * d1) / denom;
            int64_t iy = y1 + ((y2 - y1) * d1) / denom;
            append_unique_pt(raw_x, raw_y, ix, iy);
            append_unique_pt(raw_x, raw_y, x2, y2);
        }
    }
    size_t m = raw_x.size();
    if (m > 1 && raw_x[0] == raw_x[m - 1] && raw_y[0] == raw_y[m - 1]) m--;
    std::vector<int64_t> packed;
    packed.reserve(m * 2);
    for (size_t k = 0; k < m; ++k) {
        packed.push_back(raw_x[k]);
        packed.push_back(raw_y[k]);
    }
    return packed;
}

std::shared_ptr<HEFace> unpack_and_build(const std::vector<int64_t>& packed, int64_t epoch, ClipStats& stats) {
    size_t m = packed.size() / 2;
    if (m < 3) return nullptr;
    std::vector<int64_t> xs;
    std::vector<int64_t> ys;
    xs.reserve(m);
    ys.reserve(m);
    for (size_t i = 0; i < m; ++i) {
        xs.push_back(packed[i * 2]);
        ys.push_back(packed[i * 2 + 1]);
    }
    return build_dcel_polygon(xs, ys, epoch, stats);
}

std::shared_ptr<WalkHandle> make_walk_handle(
    const std::shared_ptr<HEFace>& f,
    const std::shared_ptr<HalfEdge>& e,
    int64_t step
) {
    return std::make_shared<WalkHandle>(e, e->origin, f, step);
}

std::shared_ptr<WalkHandle> advance_walk_handle(const std::shared_ptr<WalkHandle>& h) {
    auto ne = req_he(h->edge->next);
    return std::make_shared<WalkHandle>(ne, ne->origin, h->face, h->step + 1);
}

void extract_face_coords(
    const std::shared_ptr<HEFace>& f,
    std::vector<int64_t>& out_x,
    std::vector<int64_t>& out_y
) {
    auto start = req_he(f->outer);
    auto h = make_walk_handle(f, start, 0);
    int64_t guard = 0;
    while (guard < 128) {
        out_x.push_back(h->vert->x);
        out_y.push_back(h->vert->y);
        h = advance_walk_handle(h);
        guard++;
        if (h->edge == start) break;
    }
}

std::shared_ptr<HEFace> spawn_seed_polygon(LehmerRng& rng, int64_t epoch, ClipStats& stats) {
    int64_t cx = 2048 + rng.next_mod(COORD_MAX - 4096);
    int64_t cy = 2048 + rng.next_mod(COORD_MAX - 4096);
    int64_t rx = 768 + rng.next_mod(1024);
    int64_t ry = 768 + rng.next_mod(1024);
    int64_t skew = rng.next_mod(256);
    std::vector<int64_t> xs = {
        cx - rx,
        cx - rx / 2,
        cx + rx / 2,
        cx + rx,
        cx + rx / 2 - skew,
        cx - rx / 2 + skew,
    };
    std::vector<int64_t> ys = {
        cy,
        cy - ry,
        cy - ry + skew,
        cy,
        cy + ry,
        cy + ry - skew,
    };
    return build_dcel_polygon(xs, ys, epoch, stats);
}

int64_t walk_probe_face(const std::shared_ptr<HEFace>& f, int64_t px, int64_t py, ClipStats& stats) {
    auto start = req_he(f->outer);
    auto h = make_walk_handle(f, start, 0);
    int64_t perim = 0;
    bool inside = true;
    int64_t acc = 23;
    int64_t guard = 0;

    while (guard < 128) {
        auto tw = req_he(h->edge->twin);
        auto h_twin = make_walk_handle(tw->face, tw, h->step);
        int64_t x1 = h->vert->x;
        int64_t y1 = h->vert->y;
        int64_t x2 = h_twin->vert->x;
        int64_t y2 = h_twin->vert->y;
        perim += abs_int(x2 - x1) + abs_int(y2 - y1);
        int64_t cross = (x2 - x1) * (py - y1) - (y2 - y1) * (px - x1);
        if (cross < 0) inside = false;
        acc = mix_hash(acc, h->edge->id + h_twin->edge->id + abs_int(cross & 255));
        h = advance_walk_handle(h);
        stats.edge_steps++;
        guard++;
        if (h->edge == start) break;
    }
    stats.walks_done++;
    if (inside) stats.pip_inside++;
    return mix_hash(acc, perim);
}

bool try_split_face(
    const std::shared_ptr<HEFace>& f,
    LehmerRng& rng,
    int64_t epoch,
    ClipStats& stats,
    std::vector<std::shared_ptr<HEFace>>& out_children
) {
    stats.splits_attempted++;
    std::vector<int64_t> xs;
    std::vector<int64_t> ys;
    extract_face_coords(f, xs, ys);
    int64_t n = static_cast<int64_t>(xs.size());
    if (n < 3) return false;
    int64_t sx = 0;
    int64_t sy = 0;
    for (size_t i = 0; i < xs.size(); ++i) {
        sx += xs[i];
        sy += ys[i];
    }
    int64_t cx = sx / n;
    int64_t cy = sy / n;

    int64_t nx = rng.next_mod(17) - 8;
    int64_t ny = rng.next_mod(17) - 8;
    if (nx == 0 && ny == 0) {
        nx = 1;
        ny = 1;
    }
    int64_t c = nx * cx + ny * cy;
    auto p_pos = clip_halfplane_clean(xs, ys, nx, ny, c);
    auto p_neg = clip_halfplane_clean(xs, ys, -nx, -ny, -c);
    auto f1 = unpack_and_build(p_pos, epoch, stats);
    auto f2 = unpack_and_build(p_neg, epoch, stats);
    if (!f1 || !f2) {
        if (f1) teardown_face(f1);
        if (f2) teardown_face(f2);
        return false;
    }
    out_children.push_back(std::move(f1));
    out_children.push_back(std::move(f2));
    stats.splits_succeeded++;
    return true;
}

int64_t verify_face_dcel(const std::shared_ptr<HEFace>& f) {
    if (!f->alive) giveup("Dead HEFace in live_faces in halfedge_poly_clip");
    auto start = req_he(f->outer);
    auto cur = start;
    int64_t steps = 0;
    std::vector<int64_t> xs;
    std::vector<int64_t> ys;
    int64_t h = 139;

    while (true) {
        steps++;
        if (steps > 128) giveup("HalfEdge next cycle exceeded guard in halfedge_poly_clip");
        auto nxt = req_he(cur->next);
        auto prv = req_he(cur->prev);
        auto tw = req_he(cur->twin);
        if (nxt->prev != cur || prv->next != cur) {
            giveup("HalfEdge next/prev symmetry violated in halfedge_poly_clip");
        }
        if (tw->twin != cur || tw->origin != nxt->origin) {
            giveup("HalfEdge twin symmetry violated in halfedge_poly_clip");
        }
        if (cur->face != f || !cur->origin->edge) {
            giveup("HalfEdge face/vertex back-pointer violated in halfedge_poly_clip");
        }
        xs.push_back(cur->origin->x);
        ys.push_back(cur->origin->y);
        h = mix_hash(h, cur->origin->x + cur->origin->y);
        cur = nxt;
        if (cur == start) break;
    }
    if (steps < 3) giveup("Degenerate polygon (< 3 edges) in halfedge_poly_clip");
    int64_t area2 = compute_area2(xs, ys);
    if (area2 != f->area2 || area2 <= 0) {
        giveup("HEFace area2 mismatch or non-positive in halfedge_poly_clip");
    }
    return mix_hash(h, area2);
}

int64_t run_once(
    int64_t init_polys,
    int64_t epochs,
    int64_t splits_per_epoch,
    int64_t walks_per_epoch,
    int64_t seed,
    bool do_report
) {
    int64_t t0 = now_ns();
    LehmerRng rng(seed);
    ClipStats stats;
    std::vector<std::shared_ptr<HEFace>> live_faces;
    live_faces.reserve(static_cast<size_t>(init_polys));
    for (int64_t i = 0; i < init_polys; ++i) {
        auto f = spawn_seed_polygon(rng, 0, stats);
        if (f) live_faces.push_back(std::move(f));
    }
    int64_t t1 = now_ns();

    int64_t chk = 149;
    for (int64_t ep = 1; ep <= epochs; ++ep) {
        for (int64_t s = 0; s < splits_per_epoch; ++s) {
            if (live_faces.empty()) break;
            size_t idx = static_cast<size_t>(rng.next_mod(static_cast<int64_t>(live_faces.size())));
            auto target = live_faces[idx];
            std::vector<std::shared_ptr<HEFace>> children;
            if (try_split_face(target, rng, ep, stats, children)) {
                target->alive = false;
                stats.faces_retired++;
                live_faces[idx] = children[0];
                // Explicit manual cycle breaking for C++17 std::shared_ptr.
                teardown_face(target);
                if (static_cast<int64_t>(live_faces.size()) < init_polys) {
                    live_faces.push_back(children[1]);
                } else {
                    size_t drop_idx = static_cast<size_t>(rng.next_mod(static_cast<int64_t>(live_faces.size())));
                    auto dropped = live_faces[drop_idx];
                    dropped->alive = false;
                    stats.faces_retired++;
                    live_faces[drop_idx] = children[1];
                    teardown_face(dropped);
                }
            } else {
                auto fresh = spawn_seed_polygon(rng, ep, stats);
                if (fresh) {
                    target->alive = false;
                    stats.faces_retired++;
                    live_faces[idx] = std::move(fresh);
                    teardown_face(target);
                }
            }
        }

        int64_t n_live = static_cast<int64_t>(live_faces.size());
        int64_t w_acc = 0;
        for (int64_t w = 0; w < walks_per_epoch; ++w) {
            const auto& f = live_faces[static_cast<size_t>(rng.next_mod(n_live))];
            int64_t px = rng.next_mod(COORD_MAX);
            int64_t py = rng.next_mod(COORD_MAX);
            w_acc = mix_hash(w_acc, walk_probe_face(f, px, py, stats));
        }
        stats.walk_acc = (stats.walk_acc + w_acc) & MASK30;
        chk = mix_hash(chk, w_acc + ep);
    }

    int64_t total_area2 = 0;
    for (const auto& f : live_faces) {
        int64_t fh = verify_face_dcel(f);
        chk = mix_hash(chk, fh);
        total_area2 += f->area2;
    }
    int64_t final_live = static_cast<int64_t>(live_faces.size());
    chk = mix_hash(chk, final_live);
    chk = mix_hash(chk, total_area2);
    chk = mix_hash(chk, stats.faces_created);
    chk = mix_hash(chk, stats.faces_retired);
    chk = mix_hash(chk, stats.splits_succeeded);
    chk = mix_hash(chk, stats.walks_done);
    chk = mix_hash(chk, stats.edge_steps);
    chk = mix_hash(chk, stats.pip_inside);
    chk = mix_hash(chk, stats.walk_acc);
    int64_t t2 = now_ns();

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    for (auto& f : live_faces) teardown_face(f);
    live_faces.clear();
    int64_t t3 = now_ns();

    if (do_report) {
        double build_us = static_cast<double>(t1 - t0) / 1000.0;
        double work_us = static_cast<double>(t2 - t1) / 1000.0;
        double drop_us = static_cast<double>(t3 - t2) / 1000.0;
        double total_us = static_cast<double>(t3 - t0) / 1000.0;
        std::cout << std::fixed << std::setprecision(3)
                  << "PHASE_US " << build_us << " " << work_us << " " << drop_us << " " << total_us << "\n";
        std::cout << "STATS "
                  << final_live << " "
                  << stats.faces_created << " "
                  << stats.faces_retired << " "
                  << stats.splits_attempted << " "
                  << stats.splits_succeeded << " "
                  << stats.walks_done << " "
                  << stats.edge_steps << " "
                  << stats.pip_inside << " "
                  << stats.walk_acc << " "
                  << (total_area2 & MASK30) << " "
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
    int64_t init_polys = clamp_int(arg_or_default(argc, argv, 3, 128), 4, 10000);
    int64_t epochs = clamp_int(arg_or_default(argc, argv, 4, 12), 1, 200);
    int64_t splits_per_epoch = clamp_int(arg_or_default(argc, argv, 5, 48), 1, 10000);
    int64_t walks_per_epoch = clamp_int(arg_or_default(argc, argv, 6, 2000), 8, 500000);
    int64_t seed = arg_or_default(argc, argv, 7, 19740101);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(init_polys, epochs, splits_per_epoch, walks_per_epoch, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in halfedge_poly_clip");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(init_polys, epochs, splits_per_epoch, walks_per_epoch, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in halfedge_poly_clip");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << init_polys << " " << epochs << " "
              << splits_per_epoch << " " << walks_per_epoch << " "
              << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
