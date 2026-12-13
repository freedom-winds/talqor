/* Official AWFY C++17 List benchmark (tail(15, 10, 6)->length() == 10). */
#include <any>

#include "harness.h"

class Element final {
 private:
  int32_t val;
  Element* next{nullptr};

 public:
  explicit Element(int32_t v) : val(v) {}

  ~Element() { delete next; }

  [[nodiscard]] int32_t length() {
    if (next == nullptr) {
      return 1;
    }
    return 1 + next->length();
  }

  [[nodiscard]] int32_t getVal() const { return val; }
  void setVal(int32_t v) { val = v; }
  [[nodiscard]] Element* getNext() const { return next; }
  void setNext(Element* e) { next = e; }
};

class List final : public Benchmark {
 public:
  std::any benchmark() override {
    Element* x = makeList(15);
    Element* y = makeList(10);
    Element* z = makeList(6);

    Element* result = tail(x, y, z);
    const int32_t res = result->length();

    delete x;
    delete y;
    delete z;
    return res;
  }

  bool verify_result(std::any result) override {
    return 10 == std::any_cast<int32_t>(result);
  }

 private:
  [[nodiscard]] Element* makeList(int32_t length) const {
    if (length == 0) {
      return nullptr;
    }
    auto* e = new Element(length);
    e->setNext(makeList(length - 1));
    return e;
  }

  [[nodiscard]] bool isShorterThan(Element* x, Element* y) const {
    Element const* xTail = x;
    Element const* yTail = y;

    while (yTail != nullptr) {
      if (xTail == nullptr) {
        return true;
      }
      xTail = xTail->getNext();
      yTail = yTail->getNext();
    }
    return false;
  }

  Element* tail(Element* x, Element* y, Element* z) {
    if (isShorterThan(y, x)) {
      return tail(tail(x->getNext(), y, z),
                  tail(y->getNext(), z, x),
                  tail(z->getNext(), x, y));
    }
    return z;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<List>("List", argc, argv, 9, 1, 300, 1);
}
