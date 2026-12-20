// External Benchmark 2 (C++17 Reference): Olden / JOlden `Health` Hospital Simulation
//
// Bit-for-bit parity counterpart to `jolden_health.tq`.
// Uses `std::shared_ptr` across all links (`Village.back`, circular sentinel
// `ListNode.{next,prev}`, `Patient.home_village`) with explicit cycle-breaking
// `teardown_village()` at drop so zero memory leaks occur.
//
// External provenance:
//   - Rogers, Carlisle, Reppy & Hendren, ACM TOPLAS 17(2):233-263, March 1995.
//   - Cahoon & McKinley, PACT '01, pp. 280-291, 2001 (DOI: 10.1109/PACT.2001.953309).
//
// Build:
//   G:\Programs\LLVM\bin\clang++.exe -O2 -flto -std=c++17 -Wall -Wextra -Werror jolden_health.cpp -o health_cpp.exe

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
constexpr int64_t STAY_THRESHOLD = 214748364LL;
constexpr int64_t ARRIVAL_THRESHOLD = 1431655764LL;
constexpr int64_t ASSESS_TIME = 3;
constexpr int64_t INSIDE_TIME = 10;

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

int64_t my_rand(int64_t idum) {
    int64_t s = idum;
    if (s <= 0) s = 123456789LL;
    int64_t k = s / PM_IQ;
    s = PM_IA * (s - k * PM_IQ) - PM_IR * k;
    if (s < 0) s += PM_IM;
    return s;
}

struct Village;
struct ListNode;

struct Patient {
    int64_t id;
    int64_t hosps_visited = 0;
    int64_t time = 0;
    int64_t time_left = 0;
    std::shared_ptr<Village> home_village;

    Patient(int64_t id_, std::shared_ptr<Village> home)
        : id(id_), home_village(std::move(home)) {}
};

struct ListNode {
    std::shared_ptr<Patient> patient;
    std::shared_ptr<ListNode> next;
    std::shared_ptr<ListNode> prev;

    explicit ListNode(std::shared_ptr<Patient> p) : patient(std::move(p)) {}
};

inline std::shared_ptr<ListNode> req_node(const std::shared_ptr<ListNode>& n) {
    if (!n) giveup("Unexpected null ListNode pointer");
    return n;
}

inline std::shared_ptr<Patient> req_patient(const std::shared_ptr<Patient>& p) {
    if (!p) giveup("Unexpected null Patient pointer");
    return p;
}

struct PatientList {
    std::shared_ptr<ListNode> head;
    int64_t count = 0;

    PatientList() {
        auto sentinel = std::make_shared<ListNode>(nullptr);
        sentinel->next = sentinel;
        sentinel->prev = sentinel;
        head = std::move(sentinel);
    }

    bool is_empty() const { return count == 0; }

    void push_back(const std::shared_ptr<Patient>& p) {
        auto node = std::make_shared<ListNode>(p);
        auto tail = req_node(head->prev);
        node->next = head;
        node->prev = tail;
        tail->next = node;
        head->prev = node;
        count++;
    }

    std::shared_ptr<Patient> pop_front() {
        if (count == 0) return nullptr;
        auto first = req_node(head->next);
        auto second = req_node(first->next);
        head->next = second;
        second->prev = head;
        first->next.reset();
        first->prev.reset();
        count--;
        auto p = std::move(first->patient);
        first->patient.reset();
        return p;
    }

    std::shared_ptr<ListNode> unlink_node(const std::shared_ptr<ListNode>& node) {
        auto nxt = req_node(node->next);
        auto prv = req_node(node->prev);
        prv->next = nxt;
        nxt->prev = prv;
        node->next.reset();
        node->prev.reset();
        node->patient.reset();
        count--;
        return nxt;
    }

    void teardown() {
        auto cur = head->next;
        while (cur && cur != head) {
            auto nxt = cur->next;
            if (cur->patient) cur->patient->home_village.reset();
            cur->patient.reset();
            cur->next.reset();
            cur->prev.reset();
            cur = nxt;
        }
        head->next.reset();
        head->prev.reset();
        count = 0;
    }
};

struct Hospital {
    int64_t personnel;
    int64_t free_personnel;
    int64_t num_waiting_patients = 0;
    PatientList waiting;
    PatientList assess;
    PatientList inside;
    PatientList up;
    int64_t total_patients = 0;
    int64_t total_time = 0;
    int64_t total_hosps = 0;

    explicit Hospital(int64_t level)
        : personnel(int64_t{1} << (level - 1)),
          free_personnel(int64_t{1} << (level - 1)) {}
};

struct Village {
    int64_t level;
    int64_t label;
    int64_t seed;
    std::shared_ptr<Village> back;
    std::vector<std::shared_ptr<Village>> forward;
    std::shared_ptr<Hospital> hosp;

    Village(int64_t level_, int64_t label_, std::shared_ptr<Village> back_, int64_t seed_)
        : level(level_),
          label(label_),
          seed(seed_),
          back(std::move(back_)),
          hosp(std::make_shared<Hospital>(level_)) {}
};

struct SimStats {
    int64_t villages = 0;
    int64_t generated = 0;
    int64_t discharged = 0;
    int64_t transferred_up = 0;
    int64_t assessments = 0;
    int64_t admissions = 0;
    int64_t hosps_visited = 0;
    int64_t patient_time = 0;
    int64_t next_patient_id = 1;
};

std::shared_ptr<Village> create_village(
    int64_t level,
    int64_t label,
    const std::shared_ptr<Village>& back,
    int64_t seed,
    SimStats& stats
) {
    auto v = std::make_shared<Village>(level, label, back, seed);
    stats.villages++;
    if (level > 1) {
        v->forward.reserve(4);
        for (int64_t i = 0; i < 4; ++i) {
            int64_t child_seed = (seed * (i + 3) + label * 17 + i + 1) % PM_IM;
            if (child_seed <= 0) child_seed = 1234567 + i;
            v->forward.push_back(create_village(level - 1, label * 4 + i + 1, v, child_seed, stats));
        }
    }
    return v;
}

void put_in_hospital(const std::shared_ptr<Hospital>& hosp, const std::shared_ptr<Patient>& p, SimStats& stats) {
    p->hosps_visited++;
    if (hosp->free_personnel > 0) {
        hosp->free_personnel--;
        p->time += ASSESS_TIME;
        p->time_left = ASSESS_TIME;
        hosp->assess.push_back(p);
        stats.assessments++;
    } else {
        hosp->num_waiting_patients++;
        hosp->waiting.push_back(p);
    }
}

void check_patients_inside(const std::shared_ptr<Hospital>& hosp, SimStats& stats) {
    auto cur = req_node(hosp->inside.head->next);
    while (cur != hosp->inside.head) {
        auto p = req_patient(cur->patient);
        p->time_left--;
        if (p->time_left == 0) {
            hosp->free_personnel++;
            hosp->total_patients++;
            hosp->total_time += p->time;
            hosp->total_hosps += p->hosps_visited;
            stats.discharged++;
            stats.patient_time += p->time;
            stats.hosps_visited += p->hosps_visited;
            p->home_village.reset();
            cur = hosp->inside.unlink_node(cur);
        } else {
            cur = req_node(cur->next);
        }
    }
}

void check_patients_assess(const std::shared_ptr<Village>& v, SimStats& stats) {
    const auto& hosp = v->hosp;
    auto cur = req_node(hosp->assess.head->next);
    while (cur != hosp->assess.head) {
        auto p = req_patient(cur->patient);
        p->time_left--;
        if (p->time_left == 0) {
            int64_t r = my_rand(v->seed);
            v->seed = r;
            bool stay = (r > STAY_THRESHOLD) || (!v->back);
            if (stay) {
                p->time += INSIDE_TIME;
                p->time_left = INSIDE_TIME;
                hosp->inside.push_back(p);
                stats.admissions++;
            } else {
                hosp->free_personnel++;
                p->time += 1;
                hosp->up.push_back(p);
                stats.transferred_up++;
            }
            cur = hosp->assess.unlink_node(cur);
        } else {
            cur = req_node(cur->next);
        }
    }
}

void check_patients_waiting(const std::shared_ptr<Hospital>& hosp, SimStats& stats) {
    while (hosp->free_personnel > 0 && !hosp->waiting.is_empty()) {
        auto p = hosp->waiting.pop_front();
        if (!p) break;
        hosp->free_personnel--;
        hosp->num_waiting_patients--;
        p->time += ASSESS_TIME;
        p->time_left = ASSESS_TIME;
        hosp->assess.push_back(p);
        stats.assessments++;
    }
}

void generate_patient(const std::shared_ptr<Village>& v, SimStats& stats) {
    int64_t r = my_rand(v->seed);
    v->seed = r;
    if (r > ARRIVAL_THRESHOLD) {
        int64_t pid = stats.next_patient_id++;
        auto p = std::make_shared<Patient>(pid, v);
        stats.generated++;
        put_in_hospital(v->hosp, p, stats);
    }
}

void sim_village(const std::shared_ptr<Village>& v, SimStats& stats) {
    const auto& hosp = v->hosp;
    for (const auto& child : v->forward) {
        sim_village(child, stats);
        while (!child->hosp->up.is_empty()) {
            auto p = child->hosp->up.pop_front();
            if (p) put_in_hospital(hosp, p, stats);
        }
    }
    check_patients_inside(hosp, stats);
    check_patients_assess(v, stats);
    check_patients_waiting(hosp, stats);
    generate_patient(v, stats);
}

void gather_results(const std::shared_ptr<Village>& v, int64_t out_acc[2]) {
    for (const auto& child : v->forward) {
        gather_results(child, out_acc);
    }
    const auto& h = v->hosp;
    int64_t remaining = h->waiting.count + h->assess.count + h->inside.count + h->up.count;
    out_acc[0] += remaining;
    out_acc[1] = mix_hash(out_acc[1], v->label);
    out_acc[1] = mix_hash(out_acc[1], h->total_patients);
    out_acc[1] = mix_hash(out_acc[1], h->total_time);
    out_acc[1] = mix_hash(out_acc[1], h->total_hosps);
    out_acc[1] = mix_hash(out_acc[1], remaining);
}

void teardown_village(const std::shared_ptr<Village>& v) {
    for (const auto& child : v->forward) {
        teardown_village(child);
    }
    v->forward.clear();
    v->back.reset();
    v->hosp->waiting.teardown();
    v->hosp->assess.teardown();
    v->hosp->inside.teardown();
    v->hosp->up.teardown();
}

int64_t run_once(int64_t max_level, int64_t max_time, int64_t seed, bool do_report) {
    int64_t t0 = now_ns();
    SimStats stats;
    auto root = create_village(max_level, 0, nullptr, seed, stats);
    int64_t t1 = now_ns();

    for (int64_t t = 0; t < max_time; ++t) {
        sim_village(root, stats);
    }

    int64_t acc[2] = {0, 53};
    gather_results(root, acc);
    int64_t remaining = acc[0];
    int64_t chk = acc[1];
    chk = mix_hash(chk, stats.villages);
    chk = mix_hash(chk, stats.generated);
    chk = mix_hash(chk, stats.discharged);
    chk = mix_hash(chk, stats.transferred_up);
    chk = mix_hash(chk, stats.assessments);
    chk = mix_hash(chk, stats.admissions);
    chk = mix_hash(chk, stats.hosps_visited);
    chk = mix_hash(chk, stats.patient_time);
    chk = mix_hash(chk, remaining);

    if (stats.generated != stats.discharged + remaining) {
        giveup("Patient conservation violated in jolden_health");
    }
    int64_t t2 = now_ns();

    // Explicit manual cycle breaking for C++17 std::shared_ptr.
    teardown_village(root);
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
                  << stats.villages << " "
                  << stats.generated << " "
                  << stats.discharged << " "
                  << stats.transferred_up << " "
                  << stats.assessments << " "
                  << stats.admissions << " "
                  << stats.hosps_visited << " "
                  << stats.patient_time << " "
                  << remaining << "\n";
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
    int64_t max_level = clamp_int(arg_or_default(argc, argv, 3, 5), 1, 8);
    int64_t max_time = clamp_int(arg_or_default(argc, argv, 4, 500), 1, 10000);
    int64_t seed = arg_or_default(argc, argv, 5, 19950301);

    int64_t ref_chk = -1;
    for (int64_t w = 0; w < warmup; ++w) {
        int64_t c = run_once(max_level, max_time, seed, false);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during warmup in jolden_health");
    }

    for (int64_t s = 0; s < samples; ++s) {
        int64_t c = run_once(max_level, max_time, seed, true);
        if (ref_chk < 0) ref_chk = c;
        else if (c != ref_chk) giveup("Non-deterministic checksum during sample in jolden_health");
    }

    std::cout << "CHECKSUM " << ref_chk << "\n";
    std::cout << "RESULT " << samples << " " << max_level << " " << max_time << " "
              << seed << " " << ref_chk << " verified=true\n";
    return 0;
}
