/* Official AWFY C++17 Bounce benchmark (100 balls x 50 steps, checksum = 1331). */
#include <any>
#include <array>
#include <cstdlib>

#include "harness.h"
#include "som/random.h"

class Ball final {
 private:
  int32_t x{0};
  int32_t y{0};
  int32_t x_vel{0};
  int32_t y_vel{0};

 public:
  Ball() = default;

  Ball(Ball&&) = default;

  ~Ball() = default;

  explicit Ball(Random& random) {
    x = random.next() % 500;
    y = random.next() % 500;
    x_vel = (random.next() % 300) - 150;
    y_vel = (random.next() % 300) - 150;
  }

  Ball& operator=(const Ball&) = default;

  bool bounce() {
    const int32_t x_limit = 500;
    const int32_t y_limit = 500;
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

class Bounce final : public Benchmark {
 public:
  std::any benchmark() override {
    Random random;

    const int32_t ball_count = 100;
    int32_t bounces = 0;

    std::array<Ball, ball_count> balls = {};

    for (auto& ball : balls) {
      ball = Ball(random);
    }

    for (int32_t j = 0; j < 50; j += 1) {
      for (auto& ball : balls) {
        if (ball.bounce()) {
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
