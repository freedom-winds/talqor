/* AWFY C++17 ARC (shared_ptr/weak_ptr) Storage benchmark (depth = 7, checksum = 5461). */
#include <any>
#include <memory>
#include <vector>

#include "harness.h"
#include "som/random.h"

class ArrayTree final {
 public:
  std::vector<std::shared_ptr<ArrayTree>> children;
};

class Storage final : public Benchmark {
 private:
  int32_t count_{0};

 public:
  std::any benchmark() override {
    Random random;
    count_ = 0;
    std::shared_ptr<ArrayTree> result = build_tree_depth(7, random);
    (void)result;
    return count_;
  }

  bool verify_result(std::any result) override {
    return 5461 == std::any_cast<int32_t>(result);
  }

 private:
  std::shared_ptr<ArrayTree> build_tree_depth(int32_t depth, Random& random) {
    count_ += 1;
    auto node = std::make_shared<ArrayTree>();
    if (depth == 1) {
      node->children.resize(static_cast<size_t>((random.next() % 10) + 1));
      return node;
    }
    node->children.resize(4);
    for (size_t i = 0; i < 4; i += 1) {
      node->children[i] = build_tree_depth(depth - 1, random);
    }
    return node;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Storage>("Storage", argc, argv, 9, 1, 50, 1);
}
