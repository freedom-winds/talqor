/* Strong C++17 AWFY List benchmark (general size-class freelist SlabPool, iterative length/free). */
#include <cstdint>

#include "harness_strong.h"
#include "slab_pool.h"

struct Element final {
  int32_t val;
  Element* next{nullptr};

  explicit Element(int32_t v) noexcept : val(v) {}

  int32_t length() const noexcept {
    int32_t n = 0;
    const Element* cur = this;
    while (cur != nullptr) {
      n += 1;
      cur = cur->next;
    }
    return n;
  }
};

class List final {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) noexcept {
    for (int32_t i = 0; i < inner_iterations; i += 1) {
      if (benchmark() != 10) return false;
    }
    return true;
  }

 private:
  static Element* alloc_elem(int32_t v) {
    void* mem = awfy_strong::thread_slab_pool().allocate(sizeof(Element));
    return new (mem) Element(v);
  }

  static void free_list(Element* head) noexcept {
    auto& pool = awfy_strong::thread_slab_pool();
    while (head != nullptr) {
      Element* nxt = head->next;
      pool.deallocate(head, sizeof(Element));
      head = nxt;
    }
  }

  static Element* makeList(int32_t length) {
    if (length == 0) return nullptr;
    Element* e = alloc_elem(length);
    e->next = makeList(length - 1);
    return e;
  }

  static bool isShorterThan(const Element* x, const Element* y) noexcept {
    const Element* xTail = x;
    const Element* yTail = y;
    while (yTail != nullptr) {
      if (xTail == nullptr) return true;
      xTail = xTail->next;
      yTail = yTail->next;
    }
    return false;
  }

  static Element* tail(Element* x, Element* y, Element* z) noexcept {
    if (isShorterThan(y, x)) {
      return tail(tail(x->next, y, z),
                  tail(y->next, z, x),
                  tail(z->next, x, y));
    }
    return z;
  }

  static int32_t benchmark() {
    Element* x = makeList(15);
    Element* y = makeList(10);
    Element* z = makeList(6);
    Element* result = tail(x, y, z);
    const int32_t res = result->length();
    free_list(x);
    free_list(y);
    free_list(z);
    return res;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy_strong::run_benchmark<List>("List", argc, argv, 9, 1, 300, 1);
}
