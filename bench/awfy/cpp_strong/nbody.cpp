/* Strong C++17 AWFY NBody benchmark (direct fields & operator[], identical FP op order). */
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>

#include "harness_strong.h"

struct Body final {
  static constexpr double PI = 3.141592653589793;
  static constexpr double SOLAR_MASS = 4.0 * PI * PI;
  static constexpr double DAYS_PER_YEAR = 365.24;

  double x;
  double y;
  double z;
  double vx;
  double vy;
  double vz;
  double mass;

  static Body make(double px, double py, double pz, double pvx, double pvy, double pvz, double pm) noexcept {
    return {px, py, pz, pvx * DAYS_PER_YEAR, pvy * DAYS_PER_YEAR, pvz * DAYS_PER_YEAR, pm * SOLAR_MASS};
  }

  void offsetMomentum(double px, double py, double pz) noexcept {
    vx = -(px / SOLAR_MASS);
    vy = -(py / SOLAR_MASS);
    vz = -(pz / SOLAR_MASS);
  }
};

class NBodySystem final {
 private:
  static constexpr int32_t kBodiesSize = 5;
  std::array<Body, kBodiesSize> bodies_;

  static std::array<Body, kBodiesSize> createBodies() noexcept {
    std::array<Body, kBodiesSize> bodies = {
        Body::make(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0),
        Body::make(4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
                   1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05,
                   9.54791938424326609e-04),
        Body::make(8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
                   -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05,
                   2.85885980666130812e-04),
        Body::make(1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
                   2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05,
                   4.36624404335156298e-05),
        Body::make(1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
                   2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05,
                   5.15138902046611451e-05),
    };
    double px = 0.0;
    double py = 0.0;
    double pz = 0.0;
    for (int32_t i = 0; i < kBodiesSize; i += 1) {
      px += bodies[i].vx * bodies[i].mass;
      py += bodies[i].vy * bodies[i].mass;
      pz += bodies[i].vz * bodies[i].mass;
    }
    bodies[0].offsetMomentum(px, py, pz);
    return bodies;
  }

 public:
  NBodySystem() noexcept : bodies_(createBodies()) {}

  void advance(double dt) noexcept {
    for (int32_t i = 0; i < kBodiesSize; i += 1) {
      Body& iBody = bodies_[i];
      for (int32_t j = i + 1; j < kBodiesSize; j += 1) {
        Body& jBody = bodies_[j];
        const double dx = iBody.x - jBody.x;
        const double dy = iBody.y - jBody.y;
        const double dz = iBody.z - jBody.z;

        const double dSquared = (dx * dx) + (dy * dy) + (dz * dz);
        const double distance = std::sqrt(dSquared);
        const double mag = dt / (dSquared * distance);

        iBody.vx -= dx * jBody.mass * mag;
        iBody.vy -= dy * jBody.mass * mag;
        iBody.vz -= dz * jBody.mass * mag;

        jBody.vx += dx * iBody.mass * mag;
        jBody.vy += dy * iBody.mass * mag;
        jBody.vz += dz * iBody.mass * mag;
      }
    }
    for (int32_t i = 0; i < kBodiesSize; i += 1) {
      bodies_[i].x += dt * bodies_[i].vx;
      bodies_[i].y += dt * bodies_[i].vy;
      bodies_[i].z += dt * bodies_[i].vz;
    }
  }

  double energy() const noexcept {
    double e = 0.0;
    for (int32_t i = 0; i < kBodiesSize; i += 1) {
      const Body& iBody = bodies_[i];
      e += 0.5 * iBody.mass *
           ((iBody.vx * iBody.vx) + (iBody.vy * iBody.vy) + (iBody.vz * iBody.vz));
      for (int32_t j = i + 1; j < kBodiesSize; j += 1) {
        const Body& jBody = bodies_[j];
        const double dx = iBody.x - jBody.x;
        const double dy = iBody.y - jBody.y;
        const double dz = iBody.z - jBody.z;
        const double distance = std::sqrt((dx * dx) + (dy * dy) + (dz * dz));
        e -= (iBody.mass * jBody.mass) / distance;
      }
    }
    return e;
  }
};

class NBody final {
 private:
  static bool verify_result(double result, int32_t innerIterations) noexcept {
    if (innerIterations == 1) return std::abs(result - (-0.16907495402506745)) < 1e-12;
    if (innerIterations == 1000) return std::abs(result - (-0.169087605234606)) < 1e-12;
    if (innerIterations == 2500) return std::abs(result - (-0.16904494640912998)) < 1e-12;
    if (innerIterations == 6000) return std::abs(result - (-0.16906451438666262)) < 1e-12;
    if (innerIterations == 15000) return std::abs(result - (-0.169057006678299)) < 1e-12;
    if (innerIterations == 40000) return std::abs(result - (-0.16905240492390325)) < 1e-12;
    if (innerIterations == 100000) return std::abs(result - (-0.16907985939165887)) < 1e-12;
    if (innerIterations == 250000) return std::abs(result - (-0.1690859889909308)) < 1e-12;
    if (innerIterations == 600000) return std::abs(result - (-0.16909732952327347)) < 1e-12;
    if (innerIterations == 1500000) return std::abs(result - (-0.1690571525383204)) < 1e-12;
    if (innerIterations == 4000000) return std::abs(result - (-0.1690492626284344)) < 1e-12;
    if (innerIterations == 10000000) return std::abs(result - (-0.1690778416543499)) < 1e-12;
    if (innerIterations == 16000000) return std::abs(result - (-0.1690175726653723)) < 1e-12;
    std::cout << "No verification result for " << innerIterations << " found\n";
    std::cout << "Result is: " << result << "\n";
    return false;
  }

 public:
  bool inner_benchmark_loop(int32_t innerIterations) const noexcept {
    NBodySystem system{};
    for (int32_t i = 0; i < innerIterations; i += 1) {
      system.advance(0.01);
    }
    return verify_result(system.energy(), innerIterations);
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<NBody>("NBody", argc, argv, 9, 1, 1, 100000);
}
