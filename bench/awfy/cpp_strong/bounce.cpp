/* Strong C++17 AWFY Bounce benchmark (direct Ball init, static non-virtual harness). */
#include <array>
#include <cstdint>
#include <cstdlib>

#include "harness_strong.h"
#include "som/random.h"

class Ball final {
 private:
  int32_t x{0};
  int32_t y{0};
  int32_t x_vel{0};
  int32_t y_vel{0};

 public:
  Ball() = default;

  explicit Ball(Random& random) noexcept
      : x(random.next() % 500),
        y(random.next() % 500),
        x_vel((random.next() % 300) - 150),
        y_vel((random.next() % 300) - 150) {}

  bool bounce() noexcept {
    constexpr int32_t x_limit = 500;
    constexpr int32_t y_limit = 500;
    bool bounced = false;

    x += x_vel;
    y += y_vel;
    if (x > x_limit) {
      x = x_limit;
      x_vel = -std::abs(x_vel);
      bounced = true;
    }
    if (x < 0) {
      x = 0;
      x_vel = std::abs(x_vel);
      bounced = true;
    }
    if (y > y_limit) {
      y = y_limit;
      y_vel = -std::abs(y_vel);
      bounced = true;
    }
    if (y < 0) {
      y = 0;
      y_vel = std::abs(y_vel);
      bounced = true;
    }
    return bounced;
  }
};

class Bounce final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) const noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (benchmark() != 1331) return false;
    }
    return true;
  }

 private:
  static int32_t benchmark() noexcept {
    Random random;
    constexpr int32_t kBallCount = 100;
    std::array<Ball, kBallCount> balls;
    for (auto& ball : balls) {
      ball = Ball(random);
    }

    int32_t bounces = 0;
    for (int32_t j = 0; j < 50; j += 1) {
      for (auto& ball : balls) {
        if (ball.bounce()) {
          bounces += 1;
        }
      }
    }
    return bounces;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<Bounce>("Bounce", argc, argv, 9, 1, 500, 1);
}
