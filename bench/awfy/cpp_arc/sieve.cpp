/* AWFY C++17 ARC (shared_ptr/weak_ptr) Sieve benchmark (checksum = 669). */
#include <algorithm>
#include <any>
#include <memory>
#include <vector>

#include "harness.h"

class Sieve final : public Benchmark {
 public:
  std::any benchmark() override {
    constexpr int32_t kNumFlags = 5000;
    auto flags = std::make_shared<std::vector<bool>>(static_cast<size_t>(kNumFlags), true);
    return sieve(flags, kNumFlags);
  }

  bool verify_result(std::any result) override {
    return 669 == std::any_cast<int32_t>(result);
  }

 private:
  int32_t sieve(const std::shared_ptr<std::vector<bool>>& flags, int32_t size) {
    int32_t prime_count = 0;
    auto& arr = *flags;
    for (int32_t i = 2; i <= size; i += 1) {
      if (arr[static_cast<size_t>(i - 1)]) {
        prime_count += 1;
        int32_t k = i + i;
        while (k <= size) {
          arr[static_cast<size_t>(k - 1)] = false;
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
