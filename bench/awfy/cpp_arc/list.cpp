/* AWFY C++17 ARC (shared_ptr/weak_ptr) List benchmark (checksum = 10). */
#include <any>
#include <memory>

#include "harness.h"

class Element final {
 private:
  int32_t val_;
  std::shared_ptr<Element> next_;

 public:
  explicit Element(int32_t v) : val_(v) {}

  [[nodiscard]] int32_t length() const {
    if (!next_) {
      return 1;
    }
    return 1 + next_->length();
  }

  [[nodiscard]] int32_t get_val() const { return val_; }
  void set_val(int32_t v) { val_ = v; }
  [[nodiscard]] std::shared_ptr<Element> get_next() const { return next_; }
  void set_next(std::shared_ptr<Element> e) { next_ = std::move(e); }
};

class List final : public Benchmark {
 public:
  std::any benchmark() override {
    std::shared_ptr<Element> x = make_list(15);
    std::shared_ptr<Element> y = make_list(10);
    std::shared_ptr<Element> z = make_list(6);
    std::shared_ptr<Element> result = tail(x, y, z);
    return result->length();
  }

  bool verify_result(std::any result) override {
    return 10 == std::any_cast<int32_t>(result);
  }

 private:
  [[nodiscard]] std::shared_ptr<Element> make_list(int32_t length) const {
    if (length == 0) {
      return nullptr;
    }
    auto e = std::make_shared<Element>(length);
    e->set_next(make_list(length - 1));
    return e;
  }

  [[nodiscard]] bool is_shorter_than(
      const std::shared_ptr<Element>& x,
      const std::shared_ptr<Element>& y) const {
    std::shared_ptr<Element> x_tail = x;
    std::shared_ptr<Element> y_tail = y;
    while (y_tail) {
      if (!x_tail) {
        return true;
      }
      x_tail = x_tail->get_next();
      y_tail = y_tail->get_next();
    }
    return false;
  }

  std::shared_ptr<Element> tail(
      std::shared_ptr<Element> x,
      std::shared_ptr<Element> y,
      std::shared_ptr<Element> z) {
    if (is_shorter_than(y, x)) {
      return tail(
          tail(x->get_next(), y, z),
          tail(y->get_next(), z, x),
          tail(z->get_next(), x, y));
    }
    return z;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<List>("List", argc, argv, 9, 1, 300, 1);
}
