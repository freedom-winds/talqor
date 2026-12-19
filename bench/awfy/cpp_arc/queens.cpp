/* AWFY C++17 ARC (shared_ptr/weak_ptr) Queens benchmark (checksum = true). */
#include <any>
#include <memory>
#include <vector>

#include "harness.h"

class Queens final : public Benchmark {
 private:
  std::shared_ptr<std::vector<bool>> free_maxs_;
  std::shared_ptr<std::vector<bool>> free_rows_;
  std::shared_ptr<std::vector<bool>> free_mins_;
  std::shared_ptr<std::vector<int32_t>> queen_rows_;

  bool queens() {
    free_rows_ = std::make_shared<std::vector<bool>>(8, true);
    free_maxs_ = std::make_shared<std::vector<bool>>(16, true);
    free_mins_ = std::make_shared<std::vector<bool>>(16, true);
    queen_rows_ = std::make_shared<std::vector<int32_t>>(8, -1);

    const bool result = place_queen(0);

    free_rows_.reset();
    free_maxs_.reset();
    free_mins_.reset();
    queen_rows_.reset();
    return result;
  }

  bool place_queen(int32_t c) {
    for (int32_t r = 0; r < 8; r += 1) {
      if (get_row_column(r, c)) {
        (*queen_rows_)[static_cast<size_t>(r)] = c;
        set_row_column(r, c, false);
        if (c == 7) {
          return true;
        }
        if (place_queen(c + 1)) {
          return true;
        }
        set_row_column(r, c, true);
      }
    }
    return false;
  }

  bool get_row_column(int32_t r, int32_t c) const {
    return (*free_rows_)[static_cast<size_t>(r)] &&
           (*free_maxs_)[static_cast<size_t>(c + r)] &&
           (*free_mins_)[static_cast<size_t>(c - r + 7)];
  }

  void set_row_column(int32_t r, int32_t c, bool v) {
    (*free_rows_)[static_cast<size_t>(r)] = v;
    (*free_maxs_)[static_cast<size_t>(c + r)] = v;
    (*free_mins_)[static_cast<size_t>(c - r + 7)] = v;
  }

 public:
  std::any benchmark() override {
    bool result = true;
    for (int32_t i = 0; i < 10; i += 1) {
      result = result && queens();
    }
    return result;
  }

  bool verify_result(std::any result) override {
    return std::any_cast<bool>(result);
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Queens>("Queens", argc, argv, 9, 1, 160, 1);
}
