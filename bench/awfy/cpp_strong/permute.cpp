/* Strong C++17 AWFY Permute benchmark (stack array by ref, operator[], no heap churn). */
#include <array>
#include <cstdint>
#include <utility>

#include "harness_strong.h"

class Permute final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) const noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (benchmark() != 8660) return false;
    }
    return true;
  }

 private:
  static void permute(std::array<int32_t, 6>& v, int32_t& count, int32_t n) noexcept {
    count += 1;
    if (n != 0) {
      const int32_t n1 = n - 1;
      permute(v, count, n1);
      for (int32_t i = n1; i >= 0; i -= 1) {
        std::swap(v[n1], v[i]);
        permute(v, count, n1);
        std::swap(v[n1], v[i]);
      }
    }
  }

  static int32_t benchmark() noexcept {
    int32_t count = 0;
    std::array<int32_t, 6> v{};
    permute(v, count, 6);
    return count;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<Permute>("Permute", argc, argv, 9, 1, 100, 1);
}
