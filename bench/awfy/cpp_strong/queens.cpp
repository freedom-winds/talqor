/* Strong C++17 AWFY Queens benchmark (stack arrays, zero heap churn). */
#include <array>
#include <cstdint>

#include "harness_strong.h"

class Queens final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) const noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (!benchmark()) return false;
    }
    return true;
  }

 private:
  struct State {
    std::array<uint8_t, 8> free_rows;
    std::array<uint8_t, 16> free_maxs;
    std::array<uint8_t, 16> free_mins;
    std::array<int32_t, 8> queen_rows;

    State() noexcept {
      free_rows.fill(1);
      free_maxs.fill(1);
      free_mins.fill(1);
      queen_rows.fill(-1);
    }

    bool get_row_column(int32_t r, int32_t c) const noexcept {
      return free_rows[r] && free_maxs[c + r] && free_mins[c - r + 7];
    }

    void set_row_column(int32_t r, int32_t c, uint8_t v) noexcept {
      free_rows[r] = v;
      free_maxs[c + r] = v;
      free_mins[c - r + 7] = v;
    }

    bool place_queen(int32_t c) noexcept {
      for (int32_t r = 0; r < 8; r += 1) {
        if (get_row_column(r, c)) {
          queen_rows[r] = c;
          set_row_column(r, c, 0);
          if (c == 7) return true;
          if (place_queen(c + 1)) return true;
          set_row_column(r, c, 1);
        }
      }
      return false;
    }
  };

  static bool benchmark() noexcept {
    bool result = true;
    for (int32_t i = 0; i < 10; i += 1) {
      State st;
      result = result && st.place_queen(0);
    }
    return result;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<Queens>("Queens", argc, argv, 9, 1, 160, 1);
}
