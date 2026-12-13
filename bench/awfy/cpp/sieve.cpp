/* Official AWFY C++17 Sieve benchmark. */
#include <algorithm>
#include <any>
#include <array>

#include "harness.h"

class Sieve final : public Benchmark {
 public:
  std::any benchmark() override {
    const int32_t num_flags = 5000;
    std::array<bool, num_flags> flags{};

    std::fill_n(flags.begin(), num_flags, true);

    return sieve<num_flags>(flags, 5000);
  }

  bool verify_result(std::any result) override {
    return 669 == std::any_cast<int32_t>(result);
  }

 private:
  template <int32_t Size>
  int32_t sieve(std::array<bool, Size> flags, int32_t size) {
    int32_t prime_count = 0;

    for (int32_t i = 2; i <= size; i += 1) {
      if (flags[i - 1]) {
        prime_count += 1;
        int32_t k = i + i;
        while (k <= size) {
          flags[k - 1] = false;
          k += i;
        }
      }
    }
    return prime_count;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Sieve>("Sieve", argc, argv, 9, 1, 500, 1);
}
