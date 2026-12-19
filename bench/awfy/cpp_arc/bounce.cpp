/* AWFY C++17 ARC (shared_ptr/weak_ptr) Bounce benchmark (checksum = 1331). */
#include <any>
#include <cstdlib>
#include <memory>
#include <vector>

#include "harness.h"
#include "som/random.h"

class Ball final {
 private:
  int32_t x_{0};
  int32_t y_{0};
  int32_t x_vel_{0};
  int32_t y_vel_{0};

 public:
  explicit Ball(Random& random) {
    x_ = random.next() % 500;
    y_ = random.next() % 500;
    x_vel_ = (random.next() % 300) - 150;
    y_vel_ = (random.next() % 300) - 150;
  }

  bool bounce() {
    constexpr int32_t kXLimit = 500;
    constexpr int32_t kYLimit = 500;
    bool bounced = false;
    x_ += x_vel_;
    y_ += y_vel_;
    if (x_ > kXLimit) {
      x_ = kXLimit;
      x_vel_ = -std::abs(x_vel_);
      bounced = true;
    }
    if (x_ < 0) {
      x_ = 0;
      x_vel_ = std::abs(x_vel_);
      bounced = true;
    }
    if (y_ > kYLimit) {
      y_ = kYLimit;
      y_vel_ = -std::abs(y_vel_);
      bounced = true;
    }
    if (y_ < 0) {
      y_ = 0;
      y_vel_ = std::abs(y_vel_);
      bounced = true;
    }
    return bounced;
  }
};

class Bounce final : public Benchmark {
 public:
  std::any benchmark() override {
    Random random;
    constexpr int32_t kBallCount = 100;
    int32_t bounces = 0;
    std::vector<std::shared_ptr<Ball>> balls;
    balls.reserve(static_cast<size_t>(kBallCount));
    for (int32_t i = 0; i < kBallCount; i += 1) {
      balls.push_back(std::make_shared<Ball>(random));
    }
    for (int32_t j = 0; j < 50; j += 1) {
      for (const auto& ball : balls) {
        if (ball->bounce()) {
          bounces += 1;
        }
      }
    }
    return bounces;
  }

  bool verify_result(std::any result) override {
    return 1331 == std::any_cast<int32_t>(result);
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Bounce>("Bounce", argc, argv, 9, 1, 500, 1);
}
