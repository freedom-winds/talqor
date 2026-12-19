/* Strong C++17 AWFY Storage benchmark (general size-class freelist SlabPool, genuine alloc+free). */
#include <cstdint>

#include "harness_strong.h"
#include "slab_pool.h"
#include "som/random.h"

struct ArrayTree final {
  ArrayTree* children{nullptr};
  uint32_t child_count{0};
};

class Storage final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (benchmark() != 5461) return false;
    }
    return true;
  }

 private:
  int32_t count{0};

  static ArrayTree* alloc_array(uint32_t len) {
    auto* arr = static_cast<ArrayTree*>(
        awfy_strong::thread_slab_pool().allocate(static_cast<size_t>(len) * sizeof(ArrayTree)));
    for (uint32_t i = 0; i < len; i += 1) {
      arr[i].children = nullptr;
      arr[i].child_count = 0;
    }
    return arr;
  }

  static void free_array(ArrayTree* arr, uint32_t len) noexcept {
    if (arr == nullptr) return;
    for (uint32_t i = 0; i < len; i += 1) {
      if (arr[i].children != nullptr) {
        free_array(arr[i].children, arr[i].child_count);
      }
    }
    awfy_strong::thread_slab_pool().deallocate(
        arr, static_cast<size_t>(len) * sizeof(ArrayTree));
  }

  ArrayTree* build_tree_depth(int32_t depth, Random& random, uint32_t& out_len) {
    count += 1;
    if (depth == 1) {
      out_len = static_cast<uint32_t>((random.next() % 10) + 1);
      return alloc_array(out_len);
    }

    out_len = 4;
    ArrayTree* arr = alloc_array(4);
    for (uint32_t i = 0; i < 4; i += 1) {
      uint32_t child_len = 0;
      arr[i].children = build_tree_depth(depth - 1, random, child_len);
      arr[i].child_count = child_len;
    }
    return arr;
  }

  int32_t benchmark() {
    Random random;
    count = 0;
    uint32_t root_len = 0;
    ArrayTree* result = build_tree_depth(7, random, root_len);
    free_array(result, root_len);
    return count;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<Storage>("Storage", argc, argv, 9, 1, 50, 1);
}
