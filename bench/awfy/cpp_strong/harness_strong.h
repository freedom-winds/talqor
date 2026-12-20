#pragma once

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <type_traits>
#include <vector>

#if defined(_MSC_VER) && !defined(__clang__)
#include <intrin.h>
#endif

namespace awfy_strong {

// Zero-overhead cross-compiler optimization barrier preventing LTO/SCCP
// constant folding and loop-invariant hoisting across benchmark iterations.
template <typename T>
inline void do_not_optimize(T& value) noexcept {
#if defined(__clang__) || defined(__GNUC__)
  if constexpr (std::is_trivially_copyable_v<T> && sizeof(T) <= sizeof(void*) &&
                (std::is_integral_v<T> || std::is_floating_point_v<T> ||
                 std::is_pointer_v<T>)) {
    asm volatile("" : "+r,m"(value) : : "memory");
  } else {
    asm volatile("" : : "r,m"(&value) : "memory");
  }
#elif defined(_MSC_VER)
  volatile char* sink = reinterpret_cast<volatile char*>(&value);
  (void)*sink;
  _ReadWriteBarrier();
#endif
}

template <typename T>
inline void do_not_optimize_const(const T& value) noexcept {
#if defined(__clang__) || defined(__GNUC__)
  asm volatile("" : : "r,m"(&value) : "memory");
#elif defined(_MSC_VER)
  const volatile char* sink = reinterpret_cast<const volatile char*>(&value);
  (void)*sink;
  _ReadWriteBarrier();
#endif
}

inline void clobber_memory() noexcept {
#if defined(__clang__) || defined(__GNUC__)
  asm volatile("" : : : "memory");
#elif defined(_MSC_VER)
  _ReadWriteBarrier();
#endif
}

template <typename BenchT>
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#elif defined(_MSC_VER)
__declspec(noinline)
#endif
static bool invoke_inner_loop(BenchT& bench, int32_t inner_param) {
  do_not_optimize(inner_param);
  bool ok = bench.inner_benchmark_loop(inner_param);
  do_not_optimize(ok);
  clobber_memory();
  return ok;
}

template <typename BenchT>
int run_benchmark(
    const char* name,
    int argc,
    char** argv,
    int32_t default_samples,
    int32_t default_warmup,
    int32_t default_batch,
    int32_t default_inner_param) {
  int32_t samples = (argc > 1) ? std::stoi(argv[1]) : default_samples;
  int32_t warmup = (argc > 2) ? std::stoi(argv[2]) : default_warmup;
  int32_t batch = (argc > 3) ? std::stoi(argv[3]) : default_batch;
  int32_t inner_param = (argc > 4) ? std::stoi(argv[4]) : default_inner_param;

  if (samples < 1 || warmup < 0 || batch < 1 || inner_param < 1) {
    std::cerr << "Invalid AWFY CLI parameters for " << name << "\n";
    return 2;
  }

  BenchT bench{};
  do_not_optimize(bench);
  do_not_optimize(inner_param);

  for (int32_t w = 0; w < warmup; w += 1) {
    for (int32_t b = 0; b < batch; b += 1) {
      if (!invoke_inner_loop(bench, inner_param)) {
        std::cerr << "FATAL: Checksum verification failed during warmup in "
                  << name << "\n";
        return 1;
      }
    }
  }

  std::vector<double> sample_us;
  sample_us.reserve(static_cast<size_t>(samples));
  std::cout << std::fixed << std::setprecision(4);

  for (int32_t s = 0; s < samples; s += 1) {
    clobber_memory();
    const auto t0 = std::chrono::steady_clock::now();
    for (int32_t b = 0; b < batch; b += 1) {
      if (!invoke_inner_loop(bench, inner_param)) {
        std::cerr << "FATAL: Checksum verification failed in " << name << "\n";
        return 1;
      }
    }
    clobber_memory();
    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed_ns = static_cast<double>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count());
    const double us_per_iter = (elapsed_ns / 1000.0) / static_cast<double>(batch);
    sample_us.push_back(us_per_iter);
    std::cout << "SAMPLE_US=" << us_per_iter << "\n";
  }

  std::vector<double> sorted = sample_us;
  std::sort(sorted.begin(), sorted.end());
  const size_t mid = sorted.size() / 2;
  const double median_us = (sorted.size() % 2 == 1)
      ? sorted[mid]
      : 0.5 * (sorted[mid - 1] + sorted[mid]);

  std::cout << "RESULT benchmark=" << name
            << " samples=" << samples
            << " batch=" << batch
            << " inner=" << inner_param
            << " median_us=" << median_us
            << " verified=true\n";
  return 0;
}

}  // namespace awfy_strong
