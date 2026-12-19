#pragma once

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

namespace awfy_strong {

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

  for (int32_t w = 0; w < warmup; w += 1) {
    for (int32_t b = 0; b < batch; b += 1) {
      if (!bench.inner_benchmark_loop(inner_param)) {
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
    const auto t0 = std::chrono::steady_clock::now();
    for (int32_t b = 0; b < batch; b += 1) {
      if (!bench.inner_benchmark_loop(inner_param)) {
        std::cerr << "FATAL: Checksum verification failed in " << name << "\n";
        return 1;
      }
    }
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
