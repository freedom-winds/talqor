/* Strong C++17 AWFY Mandelbrot benchmark (checksum = 191 for size = 500). */
#include <cstdint>
#include <iostream>

#include "harness_strong.h"

class Mandelbrot final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) const noexcept {
    return verify_result(mandelbrot(inner_iterations), inner_iterations);
  }

 private:
  static bool verify_result(int32_t result, int32_t inner_iterations) noexcept {
    if (inner_iterations == 500) return result == 191;
    if (inner_iterations == 750) return result == 50;
    if (inner_iterations == 1) return result == 128;
    std::cout << "No verification result for " << inner_iterations << " found\n";
    std::cout << "Result is: " << result << "\n";
    return false;
  }

  static int32_t mandelbrot(int32_t size) noexcept {
    int32_t sum = 0;
    int32_t byte_acc = 0;
    int32_t bit_num = 0;

    for (int32_t y = 0; y < size; y += 1) {
      const double ci = (2.0 * y / size) - 1.0;

      for (int32_t x = 0; x < size; x += 1) {
        double zr = 0.0;
        double zrzr = 0.0;
        double zi = 0.0;
        double zizi = 0.0;
        const double cr = (2.0 * x / size) - 1.5;

        int32_t escape = 0;
        for (int32_t z = 0; z < 50; z += 1) {
          zr = zrzr - zizi + cr;
          zi = (2.0 * zr * zi) + ci;
          zrzr = zr * zr;
          zizi = zi * zi;
          if (zrzr + zizi > 4.0) {
            escape = 1;
            break;
          }
        }

        byte_acc = (byte_acc << 1) + escape;
        bit_num += 1;

        if (bit_num == 8) {
          sum ^= byte_acc;
          byte_acc = 0;
          bit_num = 0;
        } else if (x == size - 1) {
          byte_acc <<= (8 - bit_num);
          sum ^= byte_acc;
          byte_acc = 0;
          bit_num = 0;
        }
      }
    }
    return sum;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<Mandelbrot>("Mandelbrot", argc, argv, 9, 1, 1, 500);
}
