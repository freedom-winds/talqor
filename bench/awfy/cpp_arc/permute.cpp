/* AWFY C++17 ARC (shared_ptr/weak_ptr) Permute benchmark (n = 6, checksum = 8660). */
#include <any>
#include <array>
#include <memory>

#include "harness.h"

class Permute final : public Benchmark {
 private:
  int32_t count_{0};
  std::shared_ptr<std::array<int32_t, 6>> v_;

  void permute(int32_t n) {
    count_ += 1;
    if (n != 0) {
      const int32_t n1 = n - 1;
      permute(n1);
      for (int32_t i = n1; i >= 0; i -= 1) {
        swap(n1, i);
        permute(n1);
        swap(n1, i);
      }
    }
  }

  void swap(int32_t i, int32_t j) noexcept {
    const int32_t tmp = (*v_)[static_cast<size_t>(i)];
    (*v_)[static_cast<size_t>(i)] = (*v_)[static_cast<size_t>(j)];
    (*v_)[static_cast<size_t>(j)] = tmp;
  }

 public:
  std::any benchmark() override {
    count_ = 0;
    v_ = std::make_shared<std::array<int32_t, 6>>();
    permute(6);
    v_.reset();
    return count_;
  }

  bool verify_result(std::any result) override {
    return 8660 == std::any_cast<int32_t>(result);
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Permute>("Permute", argc, argv, 9, 1, 100, 1);
}
