/* Strong C++17 AWFY Sieve benchmark (pass-by-ref flags, exact k = i + i algorithm). */
#include <array>
#include <cstdint>
#include <cstring>

#include "harness_strong.h"

class Sieve final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) const noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (benchmark() != 669) return false;
    }
    return true;
  }

 private:
  static int32_t benchmark() noexcept {
    constexpr int32_t kNumFlags = 5000;
    std::array<uint8_t, kNumFlags> flags;
    std::memset(flags.data(), 1, kNumFlags);
    return sieve(flags, kNumFlags);
  }

  template <size_t Size>
  static int32_t sieve(std::array<uint8_t, Size>& flags, int32_t size) noexcept {
    int32_t prime_count = 0;
    for (int32_t i = 2; i <= size; i += 1) {
      if (flags[i - 1]) {
        prime_count += 1;
        int32_t k = i + i;
        while (k <= size) {
          flags[k - 1] = 0;
          k += i;
        }
      }
    }
    return prime_count;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<Sieve>("Sieve", argc, argv, 9, 1, 500, 1);
}
