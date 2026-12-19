/* AWFY C++17 ARC (shared_ptr/weak_ptr) DeltaBlue benchmark (inner=1200 -> true). */
#include <algorithm>
#include <any>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <vector>

#include "harness.h"

namespace {

template <typename T>
class SomVector {
 private:
  std::vector<T> storage_;
  int32_t first_idx_{0};
  int32_t last_idx_{0};

 public:
  explicit SomVector(int32_t size = 0) {
    if (size > 0) {
      storage_.resize(static_cast<size_t>(size));
    }
  }

  static SomVector<T> with(T elem) {
    SomVector<T> v(1);
    v.append(std::move(elem));
    return v;
  }

  T at(int32_t idx) const {
    if (idx < 0 || static_cast<size_t>(idx) >= storage_.size()) {
      return T{};
    }
    return storage_[static_cast<size_t>(idx)];
  }

  void append(T elem) {
    if (storage_.empty()) {
      storage_.resize(10);
    } else if (static_cast<size_t>(last_idx_) >= storage_.size()) {
      storage_.resize(storage_.size() * 2);
    }
    storage_[static_cast<size_t>(last_idx_)] = std::move(elem);
    last_idx_ += 1;
  }

  bool is_empty() const { return last_idx_ == first_idx_; }
  int32_t size() const { return last_idx_ - first_idx_; }

  T remove_first() {
    if (is_empty()) {
      return T{};
    }
    first_idx_ += 1;
    return storage_[static_cast<size_t>(first_idx_ - 1)];
  }

  template <typename Eq>
  bool remove_if(Eq&& eq) {
    if (is_empty()) {
      return false;
    }
    std::vector<T> next(storage_.size());
    int32_t new_last = 0;
    bool found = false;
    for (int32_t i = first_idx_; i < last_idx_; i += 1) {
      const T& it = storage_[static_cast<size_t>(i)];
      if (eq(it)) {
        found = true;
      } else {
        next[static_cast<size_t>(new_last)] = it;
        new_last += 1;
      }
    }
    storage_ = std::move(next);
    first_idx_ = 0;
    last_idx_ = new_last;
    return found;
  }

  template <typename Fn>
  void for_each(Fn&& fn) const {
    for (int32_t i = first_idx_; i < last_idx_; i += 1) {
      fn(storage_[static_cast<size_t>(i)]);
    }
  }

  template <typename Less>
  void sort(Less&& less) {
    std::sort(
        storage_.begin() + first_idx_,
        storage_.begin() + last_idx_,
        std::forward<Less>(less));
  }
};

enum class Sym {
  AbsoluteStrongest = 0,
  Required = 1,
  StrongPreferred = 2,
  Preferred = 3,
  StrongDefault = 4,
  Default = 5,
  WeakDefault = 6,
  AbsoluteWeakest = 7,
};

class Strength {
 public:
  Sym symbolic_value;
  int32_t arithmetic_value;

  Strength(Sym sym, int32_t val) : symbolic_value(sym), arithmetic_value(val) {}

  bool same_as(const Strength* s) const {
    return arithmetic_value == s->arithmetic_value;
  }
  bool stronger(const Strength* s) const {
    return arithmetic_value < s->arithmetic_value;
  }
  bool weaker(const Strength* s) const {
    return arithmetic_value > s->arithmetic_value;
  }
  const Strength* strongest(const Strength* s) const {
    return s->stronger(this) ? s : this;
  }
  const Strength* weakest(const Strength* s) const {
    return s->weaker(this) ? s : this;
  }

  static const Strength* of(Sym sym) {
    static const Strength kTable[8] = {
        {Sym::AbsoluteStrongest, -10000},
        {Sym::Required, -800},
        {Sym::StrongPreferred, -600},
        {Sym::Preferred, -400},
        {Sym::StrongDefault, -200},
        {Sym::Default, 0},
        {Sym::WeakDefault, 500},
        {Sym::AbsoluteWeakest, 10000},
    };
    return &kTable[static_cast<size_t>(sym)];
  }
};

enum class Direction { None = 0, Forward = 1, Backward = 2 };

class AbstractConstraint;
class Planner;

class Variable {
 public:
  int32_t value;
  // Weak back-links break Variable <-> Constraint reference cycles.
  SomVector<std::weak_ptr<AbstractConstraint>> constraints;
  std::weak_ptr<AbstractConstraint> determined_by;
  int32_t mark{0};
  const Strength* walk_strength;
  bool stay{true};

  explicit Variable(int32_t v = 0)
      : value(v),
        constraints(2),
        walk_strength(Strength::of(Sym::AbsoluteWeakest)) {}

  void add_constraint(const std::shared_ptr<AbstractConstraint>& c) {
    constraints.append(c);
  }

  void remove_constraint(const std::shared_ptr<AbstractConstraint>& c) {
    constraints.remove_if([&c](const std::weak_ptr<AbstractConstraint>& w) {
      auto locked = w.lock();
      return !locked || locked.get() == c.get();
    });
    if (determined_by.lock().get() == c.get()) {
      determined_by.reset();
    }
  }
};

class AbstractConstraint : public std::enable_shared_from_this<AbstractConstraint> {
 public:
  const Strength* strength;

  explicit AbstractConstraint(Sym s) : strength(Strength::of(s)) {}
  virtual ~AbstractConstraint() = default;

  virtual bool is_input() const { return false; }
  virtual bool is_satisfied() const = 0;
  virtual void add_to_graph() = 0;
  virtual void remove_from_graph() = 0;
  virtual void choose_method(int32_t mark) = 0;
  virtual void execute() = 0;
  virtual void mark_unsatisfied() = 0;
  virtual std::shared_ptr<Variable> get_output() const = 0;
  virtual void recalculate() = 0;
  virtual void mark_inputs(int32_t mark) = 0;
  virtual bool inputs_known(int32_t mark) const = 0;

  void add_constraint(Planner& planner);
  void destroy_constraint(Planner& planner);
  std::shared_ptr<AbstractConstraint> satisfy(int32_t mark, Planner& planner);
};

class Plan {
 private:
  SomVector<std::shared_ptr<AbstractConstraint>> items_{15};

 public:
  void append(std::shared_ptr<AbstractConstraint> c) { items_.append(std::move(c)); }
  void execute() const {
    items_.for_each([](const std::shared_ptr<AbstractConstraint>& c) { c->execute(); });
  }
};

class Planner {
 private:
  int32_t current_mark_{1};
  std::vector<std::shared_ptr<Variable>> owned_vars_;
  std::vector<std::shared_ptr<AbstractConstraint>> owned_constraints_;

  int32_t new_mark() {
    current_mark_ += 1;
    return current_mark_;
  }

  static void add_constraints_consuming_to(
      const std::shared_ptr<Variable>& v,
      SomVector<std::shared_ptr<AbstractConstraint>>& coll) {
    auto det = v->determined_by.lock();
    v->constraints.for_each([&](const std::weak_ptr<AbstractConstraint>& wc) {
      auto c = wc.lock();
      if (c && c.get() != det.get() && c->is_satisfied()) {
        coll.append(c);
      }
    });
  }

  SomVector<std::shared_ptr<AbstractConstraint>> remove_propagate_from(
      const std::shared_ptr<Variable>& out) {
    SomVector<std::shared_ptr<AbstractConstraint>> unsatisfied;
    out->determined_by.reset();
    out->walk_strength = Strength::of(Sym::AbsoluteWeakest);
    out->stay = true;
    auto todo = SomVector<std::shared_ptr<Variable>>::with(out);
    while (!todo.is_empty()) {
      auto v = todo.remove_first();
      v->constraints.for_each([&](const std::weak_ptr<AbstractConstraint>& wc) {
        auto c = wc.lock();
        if (c && !c->is_satisfied()) {
          unsatisfied.append(c);
        }
      });
      auto det = v->determined_by.lock();
      v->constraints.for_each([&](const std::weak_ptr<AbstractConstraint>& wc) {
        auto c = wc.lock();
        if (c && c.get() != det.get() && c->is_satisfied()) {
          c->recalculate();
          todo.append(c->get_output());
        }
      });
    }
    unsatisfied.sort([](const std::shared_ptr<AbstractConstraint>& c1,
                        const std::shared_ptr<AbstractConstraint>& c2) {
      return c1->strength->stronger(c2->strength);
    });
    return unsatisfied;
  }

  Plan make_plan(SomVector<std::shared_ptr<AbstractConstraint>>& sources) {
    const int32_t mark = new_mark();
    Plan plan;
    while (!sources.is_empty()) {
      auto c = sources.remove_first();
      if (c->get_output()->mark != mark && c->inputs_known(mark)) {
        plan.append(c);
        c->get_output()->mark = mark;
        add_constraints_consuming_to(c->get_output(), sources);
      }
    }
    return plan;
  }

 public:
  std::shared_ptr<Variable> make_var(int32_t val = 0) {
    auto v = std::make_shared<Variable>(val);
    owned_vars_.push_back(v);
    return v;
  }

  template <typename T, typename... Args>
  std::shared_ptr<T> make_constraint(Args&&... args) {
    auto c = std::make_shared<T>(std::forward<Args>(args)...);
    owned_constraints_.push_back(c);
    c->add_constraint(*this);
    return c;
  }

  void incremental_add(const std::shared_ptr<AbstractConstraint>& c) {
    const int32_t mark = new_mark();
    auto overridden = c->satisfy(mark, *this);
    while (overridden) {
      overridden = overridden->satisfy(mark, *this);
    }
  }

  void incremental_remove(const std::shared_ptr<AbstractConstraint>& c) {
    auto out = c->get_output();
    c->mark_unsatisfied();
    c->remove_from_graph();
    auto unsatisfied = remove_propagate_from(out);
    unsatisfied.for_each([&](const std::shared_ptr<AbstractConstraint>& u) {
      incremental_add(u);
    });
  }

  Plan extract_plan_from_constraints(
      const SomVector<std::shared_ptr<AbstractConstraint>>& cs) {
    SomVector<std::shared_ptr<AbstractConstraint>> sources;
    cs.for_each([&](const std::shared_ptr<AbstractConstraint>& c) {
      if (c->is_input() && c->is_satisfied()) {
        sources.append(c);
      }
    });
    return make_plan(sources);
  }

  bool add_propagate(const std::shared_ptr<AbstractConstraint>& c, int32_t mark) {
    auto todo = SomVector<std::shared_ptr<AbstractConstraint>>::with(c);
    while (!todo.is_empty()) {
      auto d = todo.remove_first();
      if (d->get_output()->mark == mark) {
        incremental_remove(c);
        return false;
      }
      d->recalculate();
      add_constraints_consuming_to(d->get_output(), todo);
    }
    return true;
  }

  void change(const std::shared_ptr<Variable>& var, int32_t new_value);
};

void AbstractConstraint::add_constraint(Planner& planner) {
  add_to_graph();
  planner.incremental_add(shared_from_this());
}

void AbstractConstraint::destroy_constraint(Planner& planner) {
  if (is_satisfied()) {
    planner.incremental_remove(shared_from_this());
  }
  remove_from_graph();
}

std::shared_ptr<AbstractConstraint> AbstractConstraint::satisfy(
    int32_t mark, Planner& planner) {
  choose_method(mark);
  if (is_satisfied()) {
    mark_inputs(mark);
    auto out = get_output();
    auto overridden = out->determined_by.lock();
    if (overridden) {
      overridden->mark_unsatisfied();
    }
    out->determined_by = shared_from_this();
    if (!planner.add_propagate(shared_from_this(), mark)) {
      throw std::runtime_error("Cycle encountered");
    }
    out->mark = mark;
    return overridden;
  }
  if (strength->same_as(Strength::of(Sym::Required))) {
    throw std::runtime_error("Could not satisfy a required constraint");
  }
  return nullptr;
}

class BinaryConstraint : public AbstractConstraint {
 protected:
  std::shared_ptr<Variable> v1_;
  std::shared_ptr<Variable> v2_;
  Direction direction_{Direction::None};

  static bool is_known(const std::shared_ptr<Variable>& v, int32_t mark) {
    return v->mark == mark || v->stay || v->determined_by.expired();
  }

 public:
  BinaryConstraint(std::shared_ptr<Variable> v1, std::shared_ptr<Variable> v2, Sym s)
      : AbstractConstraint(s), v1_(std::move(v1)), v2_(std::move(v2)) {}

  bool is_satisfied() const override { return direction_ != Direction::None; }

  void add_to_graph() override {
    auto self = shared_from_this();
    v1_->add_constraint(self);
    v2_->add_constraint(self);
    direction_ = Direction::None;
  }

  void remove_from_graph() override {
    auto self = shared_from_this();
    if (v1_) {
      v1_->remove_constraint(self);
    }
    if (v2_) {
      v2_->remove_constraint(self);
    }
    direction_ = Direction::None;
  }

  void choose_method(int32_t mark) override {
    if (v1_->mark == mark) {
      direction_ = (v2_->mark != mark && strength->stronger(v2_->walk_strength))
                       ? Direction::Forward
                       : Direction::None;
      return;
    }
    if (v2_->mark == mark) {
      direction_ = (v1_->mark != mark && strength->stronger(v1_->walk_strength))
                       ? Direction::Backward
                       : Direction::None;
      return;
    }
    if (v1_->walk_strength->weaker(v2_->walk_strength)) {
      direction_ = strength->stronger(v1_->walk_strength) ? Direction::Backward
                                                          : Direction::None;
      return;
    }
    direction_ = strength->stronger(v2_->walk_strength) ? Direction::Forward
                                                        : Direction::None;
  }

  void mark_inputs(int32_t mark) override {
    if (direction_ == Direction::Forward) {
      v1_->mark = mark;
    } else {
      v2_->mark = mark;
    }
  }

  bool inputs_known(int32_t mark) const override {
    return is_known((direction_ == Direction::Forward) ? v1_ : v2_, mark);
  }

  void mark_unsatisfied() override { direction_ = Direction::None; }

  std::shared_ptr<Variable> get_output() const override {
    return (direction_ == Direction::Forward) ? v2_ : v1_;
  }

  void recalculate() override {
    auto input = (direction_ == Direction::Forward) ? v1_ : v2_;
    auto output = (direction_ == Direction::Forward) ? v2_ : v1_;
    output->walk_strength = strength->weakest(input->walk_strength);
    output->stay = input->stay;
    if (output->stay) {
      execute();
    }
  }
};

class UnaryConstraint : public AbstractConstraint {
 protected:
  std::shared_ptr<Variable> output_;
  bool satisfied_{false};

 public:
  UnaryConstraint(std::shared_ptr<Variable> v, Sym s)
      : AbstractConstraint(s), output_(std::move(v)) {}

  bool is_satisfied() const override { return satisfied_; }

  void add_to_graph() override {
    output_->add_constraint(shared_from_this());
    satisfied_ = false;
  }

  void remove_from_graph() override {
    if (output_) {
      output_->remove_constraint(shared_from_this());
    }
    satisfied_ = false;
  }

  void choose_method(int32_t mark) override {
    satisfied_ = output_->mark != mark &&
                 strength->stronger(output_->walk_strength);
  }

  void mark_inputs(int32_t) override {}
  bool inputs_known(int32_t) const override { return true; }
  void mark_unsatisfied() override { satisfied_ = false; }
  std::shared_ptr<Variable> get_output() const override { return output_; }

  void recalculate() override {
    output_->walk_strength = strength;
    output_->stay = !is_input();
    if (output_->stay) {
      execute();
    }
  }
};

class EditConstraint final : public UnaryConstraint {
 public:
  EditConstraint(std::shared_ptr<Variable> v, Sym s)
      : UnaryConstraint(std::move(v), s) {}
  bool is_input() const override { return true; }
  void execute() override {}
};

class StayConstraint final : public UnaryConstraint {
 public:
  StayConstraint(std::shared_ptr<Variable> v, Sym s)
      : UnaryConstraint(std::move(v), s) {}
  void execute() override {}
};

class EqualityConstraint final : public BinaryConstraint {
 public:
  EqualityConstraint(
      std::shared_ptr<Variable> v1, std::shared_ptr<Variable> v2, Sym s)
      : BinaryConstraint(std::move(v1), std::move(v2), s) {}

  void execute() override {
    if (direction_ == Direction::Forward) {
      v2_->value = v1_->value;
    } else {
      v1_->value = v2_->value;
    }
  }
};

class ScaleConstraint final : public BinaryConstraint {
 private:
  std::shared_ptr<Variable> scale_;
  std::shared_ptr<Variable> offset_;

 public:
  ScaleConstraint(
      std::shared_ptr<Variable> src,
      std::shared_ptr<Variable> scale,
      std::shared_ptr<Variable> offset,
      std::shared_ptr<Variable> dest,
      Sym s)
      : BinaryConstraint(std::move(src), std::move(dest), s),
        scale_(std::move(scale)),
        offset_(std::move(offset)) {}

  void add_to_graph() override {
    auto self = shared_from_this();
    v1_->add_constraint(self);
    v2_->add_constraint(self);
    scale_->add_constraint(self);
    offset_->add_constraint(self);
    direction_ = Direction::None;
  }

  void remove_from_graph() override {
    auto self = shared_from_this();
    if (v1_) {
      v1_->remove_constraint(self);
    }
    if (v2_) {
      v2_->remove_constraint(self);
    }
    if (scale_) {
      scale_->remove_constraint(self);
    }
    if (offset_) {
      offset_->remove_constraint(self);
    }
    direction_ = Direction::None;
  }

  void execute() override {
    if (direction_ == Direction::Forward) {
      v2_->value = v1_->value * scale_->value + offset_->value;
    } else {
      v1_->value = (v2_->value - offset_->value) / scale_->value;
    }
  }

  void mark_inputs(int32_t mark) override {
    if (direction_ == Direction::Forward) {
      v1_->mark = mark;
    } else {
      v2_->mark = mark;
    }
    scale_->mark = mark;
    offset_->mark = mark;
  }

  bool inputs_known(int32_t mark) const override {
    const auto& in = (direction_ == Direction::Forward) ? v1_ : v2_;
    return is_known(in, mark) && is_known(scale_, mark) &&
           is_known(offset_, mark);
  }

  void recalculate() override {
    auto input = (direction_ == Direction::Forward) ? v1_ : v2_;
    auto output = (direction_ == Direction::Forward) ? v2_ : v1_;
    output->walk_strength = strength->weakest(input->walk_strength);
    output->stay = input->stay && scale_->stay && offset_->stay;
    if (output->stay) {
      execute();
    }
  }
};

void Planner::change(const std::shared_ptr<Variable>& var, int32_t new_value) {
  auto edit_c = make_constraint<EditConstraint>(var, Sym::Preferred);
  auto edit_v = SomVector<std::shared_ptr<AbstractConstraint>>::with(edit_c);
  Plan plan = extract_plan_from_constraints(edit_v);
  for (int32_t i = 0; i < 10; i += 1) {
    var->value = new_value;
    plan.execute();
  }
  edit_c->destroy_constraint(*this);
}

void chain_test(int32_t n) {
  Planner planner;
  std::vector<std::shared_ptr<Variable>> variables(static_cast<size_t>(n + 1));
  for (int32_t i = 0; i <= n; i += 1) {
    variables[static_cast<size_t>(i)] = planner.make_var();
  }
  for (int32_t i = 0; i < n; i += 1) {
    planner.make_constraint<EqualityConstraint>(
        variables[static_cast<size_t>(i)],
        variables[static_cast<size_t>(i + 1)],
        Sym::Required);
  }
  planner.make_constraint<StayConstraint>(
      variables[static_cast<size_t>(n)], Sym::StrongDefault);
  auto edit_c = planner.make_constraint<EditConstraint>(
      variables[0], Sym::Preferred);
  auto edit_v = SomVector<std::shared_ptr<AbstractConstraint>>::with(edit_c);
  Plan plan = planner.extract_plan_from_constraints(edit_v);
  for (int32_t i = 0; i < 100; i += 1) {
    variables[0]->value = i;
    plan.execute();
    if (variables[static_cast<size_t>(n)]->value != i) {
      throw std::runtime_error("Chain test failed!");
    }
  }
  edit_c->destroy_constraint(planner);
}

void projection_test(int32_t n) {
  Planner planner;
  SomVector<std::shared_ptr<Variable>> dests;
  auto scale = planner.make_var(10);
  auto offset = planner.make_var(1000);
  std::shared_ptr<Variable> src;
  std::shared_ptr<Variable> dst;
  for (int32_t i = 1; i <= n; i += 1) {
    src = planner.make_var(i);
    dst = planner.make_var(i);
    dests.append(dst);
    planner.make_constraint<StayConstraint>(src, Sym::Default);
    planner.make_constraint<ScaleConstraint>(
        src, scale, offset, dst, Sym::Required);
  }
  planner.change(src, 17);
  if (dst->value != 1170) {
    throw std::runtime_error("Projection test 1 failed!");
  }
  planner.change(dst, 1050);
  if (src->value != 5) {
    throw std::runtime_error("Projection test 2 failed!");
  }
  planner.change(scale, 5);
  for (int32_t i = 0; i < n - 1; i += 1) {
    if (dests.at(i)->value != (i + 1) * 5 + 1000) {
      throw std::runtime_error("Projection test 3 failed!");
    }
  }
  planner.change(offset, 2000);
  for (int32_t i = 0; i < n - 1; i += 1) {
    if (dests.at(i)->value != (i + 1) * 5 + 2000) {
      throw std::runtime_error("Projection test 4 failed!");
    }
  }
}

}  // namespace

class DeltaBlue final : public Benchmark {
 public:
  bool inner_benchmark_loop(int32_t inner_iterations) override {
    chain_test(inner_iterations);
    projection_test(inner_iterations);
    return true;
  }

  std::any benchmark() override {
    throw std::logic_error("should not be reached");
  }

  bool verify_result(std::any) override {
    throw std::logic_error("should not be reached");
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<DeltaBlue>("DeltaBlue", argc, argv, 9, 1, 5, 1200);
}
