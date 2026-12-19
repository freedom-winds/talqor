/* Strong C++17 AWFY Towers benchmark (general size-class freelist SlabPool, operator[], iterative free). */
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

#include "harness_strong.h"
#include "slab_pool.h"

struct TowersDisk final {
  int32_t size;
  TowersDisk* next{nullptr};

  explicit TowersDisk(int32_t s) noexcept : size(s) {}
};

class Towers final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (benchmark() != 8191) return false;
    }
    return true;
  }

 private:
  std::array<TowersDisk*, 3> piles{};
  int32_t moves_done{0};

  static TowersDisk* alloc_disk(int32_t size) {
    void* mem = awfy_strong::thread_slab_pool().allocate(sizeof(TowersDisk));
    return new (mem) TowersDisk(size);
  }

  static void free_pile(TowersDisk* disk) noexcept {
    auto& pool = awfy_strong::thread_slab_pool();
    while (disk != nullptr) {
      TowersDisk* nxt = disk->next;
      pool.deallocate(disk, sizeof(TowersDisk));
      disk = nxt;
    }
  }

  int32_t benchmark() {
    piles = {nullptr, nullptr, nullptr};
    build_tower_at(0, 13);
    moves_done = 0;
    move_disks(13, 0, 1);
    for (TowersDisk* disk : piles) {
      free_pile(disk);
    }
    return moves_done;
  }

  void push_disk(TowersDisk* disk, int32_t pile) {
    TowersDisk* top = piles[pile];
    if (top != nullptr && disk->size >= top->size) {
      std::cerr << "Cannot put a big disk on a smaller one";
      std::exit(1);
    }
    disk->next = top;
    piles[pile] = disk;
  }

  TowersDisk* pop_disk_from(int32_t pile) {
    TowersDisk* top = piles[pile];
    if (top == nullptr) {
      std::cerr << "Attempting to remove a disk from an empty pile";
      std::exit(1);
    }
    piles[pile] = top->next;
    top->next = nullptr;
    return top;
  }

  void move_top_disk(int32_t from_pile, int32_t to_pile) {
    push_disk(pop_disk_from(from_pile), to_pile);
    moves_done += 1;
  }

  void build_tower_at(int32_t pile, int32_t disks) {
    for (int32_t i = disks; i >= 0; i -= 1) {
      push_disk(alloc_disk(i), pile);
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
  return awfy_strong::run_benchmark<Towers>("Towers", argc, argv, 9, 1, 50, 1);
}
