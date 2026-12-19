/* AWFY C++17 ARC (shared_ptr/weak_ptr) Towers benchmark (checksum = 8191). */
#include <any>
#include <array>
#include <cstdlib>
#include <iostream>
#include <memory>

#include "harness.h"

class TowersDisk final {
 private:
  const int32_t size_;
  std::shared_ptr<TowersDisk> next_;

 public:
  explicit TowersDisk(int32_t size) : size_(size) {}

  [[nodiscard]] int32_t get_size() const { return size_; }
  [[nodiscard]] std::shared_ptr<TowersDisk> get_next() const { return next_; }
  void set_next(std::shared_ptr<TowersDisk> disk) { next_ = std::move(disk); }
};

class Towers final : public Benchmark {
 private:
  std::array<std::shared_ptr<TowersDisk>, 3> piles_{};
  int32_t moves_done_{0};

 public:
  std::any benchmark() override {
    piles_ = std::array<std::shared_ptr<TowersDisk>, 3>{};
    build_tower_at(0, 13);
    moves_done_ = 0;
    move_disks(13, 0, 1);
    piles_ = std::array<std::shared_ptr<TowersDisk>, 3>{};
    return moves_done_;
  }

  bool verify_result(std::any result) override {
    return 8191 == std::any_cast<int32_t>(result);
  }

 private:
  void push_disk(std::shared_ptr<TowersDisk> disk, int32_t pile) {
    std::shared_ptr<TowersDisk> top = piles_[static_cast<size_t>(pile)];
    if (top && (disk->get_size() >= top->get_size())) {
      std::cerr << "Cannot put a big disk on a smaller one\n";
      std::exit(1);
    }
    disk->set_next(top);
    piles_[static_cast<size_t>(pile)] = std::move(disk);
  }

  std::shared_ptr<TowersDisk> pop_disk_from(int32_t pile) {
    std::shared_ptr<TowersDisk> top = piles_[static_cast<size_t>(pile)];
    if (!top) {
      std::cerr << "Attempting to remove a disk from an empty pile\n";
      std::exit(1);
    }
    piles_[static_cast<size_t>(pile)] = top->get_next();
    top->set_next(nullptr);
    return top;
  }

  void move_top_disk(int32_t from_pile, int32_t to_pile) {
    push_disk(pop_disk_from(from_pile), to_pile);
    moves_done_ += 1;
  }

  void build_tower_at(int32_t pile, int32_t disks) {
    for (int32_t i = disks; i >= 0; i -= 1) {
      push_disk(std::make_shared<TowersDisk>(i), pile);
    }
  }

  void move_disks(int32_t disks, int32_t from_pile, int32_t to_pile) {
    if (disks == 1) {
      move_top_disk(from_pile, to_pile);
    } else {
      const int32_t other_pile = (3 - from_pile) - to_pile;
      move_disks(disks - 1, from_pile, other_pile);
      move_top_disk(from_pile, to_pile);
      move_disks(disks - 1, other_pile, to_pile);
    }
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Towers>("Towers", argc, argv, 9, 1, 50, 1);
}
