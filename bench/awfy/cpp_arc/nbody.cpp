/* AWFY C++17 ARC (shared_ptr/weak_ptr) NBody benchmark (checksum = -0.16907985939165887). */
#include <any>
#include <cmath>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

#include "harness.h"

class Body final {
 private:
  constexpr static double PI = 3.141592653589793;
  constexpr static double SOLAR_MASS = 4.0 * PI * PI;
  constexpr static double DAYS_PER_YEAR = 365.24;

  double x_;
  double y_;
  double z_;
  double vx_;
  double vy_;
  double vz_;
  double mass_;

 public:
  Body(double x, double y, double z, double vx, double vy, double vz, double mass)
      : x_(x),
        y_(y),
        z_(z),
        vx_(vx * DAYS_PER_YEAR),
        vy_(vy * DAYS_PER_YEAR),
        vz_(vz * DAYS_PER_YEAR),
        mass_(mass * SOLAR_MASS) {}

  [[nodiscard]] double get_x() const { return x_; }
  [[nodiscard]] double get_y() const { return y_; }
  [[nodiscard]] double get_z() const { return z_; }
  [[nodiscard]] double get_vx() const { return vx_; }
  [[nodiscard]] double get_vy() const { return vy_; }
  [[nodiscard]] double get_vz() const { return vz_; }
  [[nodiscard]] double get_mass() const { return mass_; }

  void set_x(double x) { x_ = x; }
  void set_y(double y) { y_ = y; }
  void set_z(double z) { z_ = z; }
  void set_vx(double vx) { vx_ = vx; }
  void set_vy(double vy) { vy_ = vy; }
  void set_vz(double vz) { vz_ = vz; }

  void offset_momentum(double px, double py, double pz) {
    vx_ = -(px / SOLAR_MASS);
    vy_ = -(py / SOLAR_MASS);
    vz_ = -(pz / SOLAR_MASS);
  }

  static std::shared_ptr<Body> jupiter() {
    return std::make_shared<Body>(
        4.84143144246472090e+00, -1.16032004402742839e+00,
        -1.03622044471123109e-01, 1.66007664274403694e-03,
        7.69901118419740425e-03, -6.90460016972063023e-05,
        9.54791938424326609e-04);
  }
  static std::shared_ptr<Body> saturn() {
    return std::make_shared<Body>(
        8.34336671824457987e+00, 4.12479856412430479e+00,
        -4.03523417114321381e-01, -2.76742510726862411e-03,
        4.99852801234917238e-03, 2.30417297573763929e-05,
        2.85885980666130812e-04);
  }
  static std::shared_ptr<Body> uranus() {
    return std::make_shared<Body>(
        1.28943695621391310e+01, -1.51111514016986312e+01,
        -2.23307578892655734e-01, 2.96460137564761618e-03,
        2.37847173959480950e-03, -2.96589568540237556e-05,
        4.36624404335156298e-05);
  }
  static std::shared_ptr<Body> neptune() {
    return std::make_shared<Body>(
        1.53796971148509165e+01, -2.59193146099879641e+01,
        1.79258772950371181e-01, 2.68067772490389322e-03,
        1.62824170038242295e-03, -9.51592254519715870e-05,
        5.15138902046611451e-05);
  }
  static std::shared_ptr<Body> sun() {
    return std::make_shared<Body>(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0);
  }
};

class NBodySystem final {
 private:
  static constexpr size_t kBodiesSize = 5;
  std::vector<std::shared_ptr<Body>> bodies_;

  static std::vector<std::shared_ptr<Body>> create_bodies() {
    std::vector<std::shared_ptr<Body>> bodies = {
        Body::sun(), Body::jupiter(), Body::saturn(),
        Body::uranus(), Body::neptune(),
    };
    double px = 0.0;
    double py = 0.0;
    double pz = 0.0;
    for (size_t i = 0; i < kBodiesSize; i += 1) {
      px += bodies[i]->get_vx() * bodies[i]->get_mass();
      py += bodies[i]->get_vy() * bodies[i]->get_mass();
      pz += bodies[i]->get_vz() * bodies[i]->get_mass();
    }
    bodies[0]->offset_momentum(px, py, pz);
    return bodies;
  }

 public:
  NBodySystem() : bodies_(create_bodies()) {}

  void advance(double dt) {
    for (size_t i = 0; i < kBodiesSize; i += 1) {
      const auto& i_body = bodies_[i];
      for (size_t j = i + 1; j < kBodiesSize; j += 1) {
        const auto& j_body = bodies_[j];
        const double dx = i_body->get_x() - j_body->get_x();
        const double dy = i_body->get_y() - j_body->get_y();
        const double dz = i_body->get_z() - j_body->get_z();
        const double d_squared = (dx * dx) + (dy * dy) + (dz * dz);
        const double distance = std::sqrt(d_squared);
        const double mag = dt / (d_squared * distance);
        i_body->set_vx(i_body->get_vx() - (dx * j_body->get_mass() * mag));
        i_body->set_vy(i_body->get_vy() - (dy * j_body->get_mass() * mag));
        i_body->set_vz(i_body->get_vz() - (dz * j_body->get_mass() * mag));
        j_body->set_vx(j_body->get_vx() + (dx * i_body->get_mass() * mag));
        j_body->set_vy(j_body->get_vy() + (dy * i_body->get_mass() * mag));
        j_body->set_vz(j_body->get_vz() + (dz * i_body->get_mass() * mag));
      }
    }
    for (size_t i = 0; i < kBodiesSize; i += 1) {
      const auto& b = bodies_[i];
      b->set_x(b->get_x() + (dt * b->get_vx()));
      b->set_y(b->get_y() + (dt * b->get_vy()));
      b->set_z(b->get_z() + (dt * b->get_vz()));
    }
  }

  double energy() const {
    double e = 0.0;
    for (size_t i = 0; i < kBodiesSize; i += 1) {
      const auto& i_body = bodies_[i];
      e += 0.5 * i_body->get_mass() *
           ((i_body->get_vx() * i_body->get_vx()) +
            (i_body->get_vy() * i_body->get_vy()) +
            (i_body->get_vz() * i_body->get_vz()));
      for (size_t j = i + 1; j < kBodiesSize; j += 1) {
        const auto& j_body = bodies_[j];
        const double dx = i_body->get_x() - j_body->get_x();
        const double dy = i_body->get_y() - j_body->get_y();
        const double dz = i_body->get_z() - j_body->get_z();
        const double distance = std::sqrt((dx * dx) + (dy * dy) + (dz * dz));
        e -= (i_body->get_mass() * j_body->get_mass()) / distance;
      }
    }
    return e;
  }
};

class NBody final : public Benchmark {
 private:
  static bool verify_result(double result, int32_t inner_iterations) {
    if (inner_iterations == 1) {
      return std::abs(result - (-0.16907495402506745)) < 1e-12;
    }
    if (inner_iterations == 1000) {
      return std::abs(result - (-0.169087605234606)) < 1e-12;
    }
    if (inner_iterations == 2500) {
      return std::abs(result - (-0.16904494640912998)) < 1e-12;
    }
    if (inner_iterations == 6000) {
      return std::abs(result - (-0.16906451438666262)) < 1e-12;
    }
    if (inner_iterations == 15000) {
      return std::abs(result - (-0.169057006678299)) < 1e-12;
    }
    if (inner_iterations == 40000) {
      return std::abs(result - (-0.16905240492390325)) < 1e-12;
    }
    if (inner_iterations == 100000) {
      return std::abs(result - (-0.16907985939165887)) < 1e-12;
    }
    if (inner_iterations == 250000) {
      return std::abs(result - (-0.1690859889909308)) < 1e-12;
    }
    if (inner_iterations == 600000) {
      return std::abs(result - (-0.16909732952327347)) < 1e-12;
    }
    if (inner_iterations == 1500000) {
      return std::abs(result - (-0.1690571525383204)) < 1e-12;
    }
    if (inner_iterations == 4000000) {
      return std::abs(result - (-0.1690492626284344)) < 1e-12;
    }
    if (inner_iterations == 10000000) {
      return std::abs(result - (-0.1690778416543499)) < 1e-12;
    }
    if (inner_iterations == 16000000) {
      return std::abs(result - (-0.1690175726653723)) < 1e-12;
    }
    std::cout << "No verification result for " << inner_iterations << " found\n";
    std::cout << "Result is: " << result << "\n";
    return false;
  }

 public:
  bool inner_benchmark_loop(int32_t inner_iterations) override {
    NBodySystem system;
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      system.advance(0.01);
    }
    return verify_result(system.energy(), inner_iterations);
  }

  std::any benchmark() override {
    throw std::runtime_error("Should never be reached");
  }
  bool verify_result(std::any) override {
    throw std::runtime_error("Should never be reached");
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<NBody>("NBody", argc, argv, 9, 1, 1, 100000);
}
