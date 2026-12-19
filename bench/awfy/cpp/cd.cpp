/* Official AWFY C++17 CD benchmark (Collision Detector; 100 aircraft -> 4305 collisions). */
#include <any>
#include <cmath>
#include <cstdint>
#include <deque>
#include <iostream>
#include <limits>
#include <optional>
#include <stdexcept>
#include <vector>

#include "harness.h"

namespace {

constexpr double kMinX = 0.0;
constexpr double kMinY = 0.0;
constexpr double kMaxX = 1000.0;
constexpr double kMaxY = 1000.0;
constexpr double kMinZ = 0.0;
constexpr double kMaxZ = 10.0;
constexpr double kProximityRadius = 1.0;
constexpr double kGoodVoxelSize = kProximityRadius * 2.0;

int32_t compare_numbers(double a, double b) {
  if (a == b) {
    return 0;
  }
  if (a < b) {
    return -1;
  }
  if (a > b) {
    return 1;
  }
  return (a == a) ? 1 : -1;
}

struct Vector2D {
  double x;
  double y;

  Vector2D plus(const Vector2D& other) const {
    return Vector2D{x + other.x, y + other.y};
  }

  Vector2D minus(const Vector2D& other) const {
    return Vector2D{x - other.x, y - other.y};
  }

  int32_t compare_to(const Vector2D& other) const {
    const int32_t res = compare_numbers(x, other.x);
    if (res != 0) {
      return res;
    }
    return compare_numbers(y, other.y);
  }
};

struct Vector3D {
  double x;
  double y;
  double z;

  Vector3D plus(const Vector3D& other) const {
    return Vector3D{x + other.x, y + other.y, z + other.z};
  }

  Vector3D minus(const Vector3D& other) const {
    return Vector3D{x - other.x, y - other.y, z - other.z};
  }

  double dot(const Vector3D& other) const {
    return x * other.x + y * other.y + z * other.z;
  }

  double squared_magnitude() const { return dot(*this); }
  double magnitude() const { return std::sqrt(squared_magnitude()); }

  Vector3D times(double amount) const {
    return Vector3D{x * amount, y * amount, z * amount};
  }
};

const Vector2D kHorizontal{kGoodVoxelSize, 0.0};
const Vector2D kVertical{0.0, kGoodVoxelSize};

enum class Color { Red, Black };

template <typename K, typename V>
class RedBlackTree {
 private:
  struct Node {
    K key;
    V value;
    Node* left{nullptr};
    Node* right{nullptr};
    Node* parent{nullptr};
    Color color{Color::Red};

    Node(const K& k, const V& v) : key(k), value(v) {}
  };

  struct InsertResult {
    bool is_new_entry;
    Node* new_node;
    std::optional<V> old_value;
  };

  Node* root_{nullptr};

  static Node* tree_minimum(Node* x) {
    Node* current = x;
    while (current->left != nullptr) {
      current = current->left;
    }
    return current;
  }

  static Node* successor(Node* x) {
    if (x->right != nullptr) {
      return tree_minimum(x->right);
    }
    Node* y = x->parent;
    while (y != nullptr && x == y->right) {
      x = y;
      y = y->parent;
    }
    return y;
  }

  Node* find_node(const K& key) const {
    Node* current = root_;
    while (current != nullptr) {
      const int32_t cmp = key.compare_to(current->key);
      if (cmp == 0) {
        return current;
      }
      current = (cmp < 0) ? current->left : current->right;
    }
    return nullptr;
  }

  InsertResult tree_insert(const K& key, const V& value) {
    Node* y = nullptr;
    Node* x = root_;
    while (x != nullptr) {
      y = x;
      const int32_t cmp = key.compare_to(x->key);
      if (cmp < 0) {
        x = x->left;
      } else if (cmp > 0) {
        x = x->right;
      } else {
        V old_val = x->value;
        x->value = value;
        return InsertResult{false, nullptr, old_val};
      }
    }
    Node* z = new Node(key, value);
    z->parent = y;
    if (y == nullptr) {
      root_ = z;
    } else if (key.compare_to(y->key) < 0) {
      y->left = z;
    } else {
      y->right = z;
    }
    return InsertResult{true, z, std::nullopt};
  }

  void left_rotate(Node* x) {
    Node* y = x->right;
    x->right = y->left;
    if (y->left != nullptr) {
      y->left->parent = x;
    }
    y->parent = x->parent;
    if (x->parent == nullptr) {
      root_ = y;
    } else if (x == x->parent->left) {
      x->parent->left = y;
    } else {
      x->parent->right = y;
    }
    y->left = x;
    x->parent = y;
  }

  void right_rotate(Node* y) {
    Node* x = y->left;
    y->left = x->right;
    if (x->right != nullptr) {
      x->right->parent = y;
    }
    x->parent = y->parent;
    if (y->parent == nullptr) {
      root_ = x;
    } else if (y == y->parent->left) {
      y->parent->left = x;
    } else {
      y->parent->right = x;
    }
    x->right = y;
    y->parent = x;
  }

  void remove_fixup(Node* x, Node* x_parent) {
    while (x != root_ && (x == nullptr || x->color == Color::Black)) {
      if (x == x_parent->left) {
        Node* w = x_parent->right;
        if (w->color == Color::Red) {
          w->color = Color::Black;
          x_parent->color = Color::Red;
          left_rotate(x_parent);
          w = x_parent->right;
        }
        if ((w->left == nullptr || w->left->color == Color::Black) &&
            (w->right == nullptr || w->right->color == Color::Black)) {
          w->color = Color::Red;
          x = x_parent;
          x_parent = x->parent;
        } else {
          if (w->right == nullptr || w->right->color == Color::Black) {
            w->left->color = Color::Black;
            w->color = Color::Red;
            right_rotate(w);
            w = x_parent->right;
          }
          w->color = x_parent->color;
          x_parent->color = Color::Black;
          if (w->right != nullptr) {
            w->right->color = Color::Black;
          }
          left_rotate(x_parent);
          x = root_;
          x_parent = x->parent;
        }
      } else {
        Node* w = x_parent->left;
        if (w->color == Color::Red) {
          w->color = Color::Black;
          x_parent->color = Color::Red;
          right_rotate(x_parent);
          w = x_parent->left;
        }
        if ((w->right == nullptr || w->right->color == Color::Black) &&
            (w->left == nullptr || w->left->color == Color::Black)) {
          w->color = Color::Red;
          x = x_parent;
          x_parent = x->parent;
        } else {
          if (w->left == nullptr || w->left->color == Color::Black) {
            w->right->color = Color::Black;
            w->color = Color::Red;
            left_rotate(w);
            w = x_parent->left;
          }
          w->color = x_parent->color;
          x_parent->color = Color::Black;
          if (w->left != nullptr) {
            w->left->color = Color::Black;
          }
          right_rotate(x_parent);
          x = root_;
          x_parent = x->parent;
        }
      }
    }
    if (x != nullptr) {
      x->color = Color::Black;
    }
  }

  void clear() {
    if (root_ == nullptr) {
      return;
    }
    std::vector<Node*> stack;
    stack.push_back(root_);
    while (!stack.empty()) {
      Node* n = stack.back();
      stack.pop_back();
      if (n->left != nullptr) {
        stack.push_back(n->left);
      }
      if (n->right != nullptr) {
        stack.push_back(n->right);
      }
      delete n;
    }
    root_ = nullptr;
  }

 public:
  RedBlackTree() = default;
  ~RedBlackTree() { clear(); }
  RedBlackTree(const RedBlackTree&) = delete;
  RedBlackTree& operator=(const RedBlackTree&) = delete;

  std::optional<V> put(const K& key, const V& value) {
    const InsertResult res = tree_insert(key, value);
    if (!res.is_new_entry) {
      return res.old_value;
    }
    Node* x = res.new_node;
    while (x != root_ && x->parent->color == Color::Red) {
      if (x->parent == x->parent->parent->left) {
        Node* y = x->parent->parent->right;
        if (y != nullptr && y->color == Color::Red) {
          x->parent->color = Color::Black;
          y->color = Color::Black;
          x->parent->parent->color = Color::Red;
          x = x->parent->parent;
        } else {
          if (x == x->parent->right) {
            x = x->parent;
            left_rotate(x);
          }
          x->parent->color = Color::Black;
          x->parent->parent->color = Color::Red;
          right_rotate(x->parent->parent);
        }
      } else {
        Node* y = x->parent->parent->left;
        if (y != nullptr && y->color == Color::Red) {
          x->parent->color = Color::Black;
          y->color = Color::Black;
          x->parent->parent->color = Color::Red;
          x = x->parent->parent;
        } else {
          if (x == x->parent->left) {
            x = x->parent;
            right_rotate(x);
          }
          x->parent->color = Color::Black;
          x->parent->parent->color = Color::Red;
          left_rotate(x->parent->parent);
        }
      }
    }
    root_->color = Color::Black;
    return std::nullopt;
  }

  std::optional<V> remove(const K& key) {
    Node* z = find_node(key);
    if (z == nullptr) {
      return std::nullopt;
    }
    Node* y = (z->left == nullptr || z->right == nullptr) ? z : successor(z);
    Node* x = (y->left != nullptr) ? y->left : y->right;
    Node* x_parent = nullptr;
    if (x != nullptr) {
      x->parent = y->parent;
      x_parent = x->parent;
    } else {
      x_parent = y->parent;
    }
    if (y->parent == nullptr) {
      root_ = x;
    } else if (y == y->parent->left) {
      y->parent->left = x;
    } else {
      y->parent->right = x;
    }
    if (y != z) {
      if (y->color == Color::Black) {
        remove_fixup(x, x_parent);
      }
      y->parent = z->parent;
      y->color = z->color;
      y->left = z->left;
      y->right = z->right;
      if (z->left != nullptr) {
        z->left->parent = y;
      }
      if (z->right != nullptr) {
        z->right->parent = y;
      }
      if (z->parent != nullptr) {
        if (z->parent->left == z) {
          z->parent->left = y;
        } else {
          z->parent->right = y;
        }
      } else {
        root_ = y;
      }
    } else if (y->color == Color::Black) {
      remove_fixup(x, x_parent);
    }
    V removed = z->value;
    delete z;
    return removed;
  }

  std::optional<V> get(const K& key) const {
    Node* n = find_node(key);
    if (n == nullptr) {
      return std::nullopt;
    }
    return n->value;
  }

  template <typename Fn>
  void for_each(Fn&& fn) const {
    if (root_ == nullptr) {
      return;
    }
    Node* current = tree_minimum(root_);
    while (current != nullptr) {
      fn(current->key, current->value);
      current = successor(current);
    }
  }
};

struct CallSign {
  int32_t value;

  int32_t compare_to(const CallSign& other) const {
    if (value == other.value) {
      return 0;
    }
    return (value < other.value) ? -1 : 1;
  }
};

struct Collision {
  CallSign aircraft_a;
  CallSign aircraft_b;
  Vector3D position;
};

struct Motion {
  CallSign call_sign;
  Vector3D pos_one;
  Vector3D pos_two;

  Vector3D delta() const { return pos_two.minus(pos_one); }

  std::optional<Vector3D> find_intersection(const Motion& other) const {
    const Vector3D init1 = pos_one;
    const Vector3D init2 = other.pos_one;
    const Vector3D vec1 = delta();
    const Vector3D vec2 = other.delta();
    const double radius = kProximityRadius;

    const double a = vec2.minus(vec1).squared_magnitude();
    if (a != 0.0) {
      const double b = 2.0 * init1.minus(init2).dot(vec1.minus(vec2));
      const double c =
          -radius * radius + init2.minus(init1).squared_magnitude();
      const double discr = b * b - 4.0 * a * c;
      if (discr < 0.0) {
        return std::nullopt;
      }
      const double v1 = (-b - std::sqrt(discr)) / (2.0 * a);
      const double v2 = (-b + std::sqrt(discr)) / (2.0 * a);
      if (v1 <= v2 && ((v1 <= 1.0 && 1.0 <= v2) || (v1 <= 0.0 && 0.0 <= v2) ||
                       (0.0 <= v1 && v2 <= 1.0))) {
        const double v = (v1 <= 0.0) ? 0.0 : v1;
        const Vector3D result1 = init1.plus(vec1.times(v));
        const Vector3D result2 = init2.plus(vec2.times(v));
        const Vector3D result = result1.plus(result2).times(0.5);
        if (result.x >= kMinX && result.x <= kMaxX && result.y >= kMinY &&
            result.y <= kMaxY && result.z >= kMinZ && result.z <= kMaxZ) {
          return result;
        }
      }
      return std::nullopt;
    }

    const double dist = init2.minus(init1).magnitude();
    if (dist <= radius) {
      return init1.plus(init2).times(0.5);
    }
    return std::nullopt;
  }
};

struct Aircraft {
  CallSign call_sign;
  Vector3D position;
};

bool is_in_voxel(const Vector2D& voxel, const Motion& motion) {
  if (voxel.x > kMaxX || voxel.x < kMinX || voxel.y > kMaxY ||
      voxel.y < kMinY) {
    return false;
  }
  const Vector3D& init = motion.pos_one;
  const Vector3D& fin = motion.pos_two;
  const double v_s = kGoodVoxelSize;
  const double r = kProximityRadius / 2.0;
  const double inf_pos = std::numeric_limits<double>::infinity();
  const double inf_neg = -inf_pos;

  const double v_x = voxel.x;
  const double x0 = init.x;
  const double xv = fin.x - init.x;

  const double v_y = voxel.y;
  const double y0 = init.y;
  const double yv = fin.y - init.y;

  double low_x = 0.0;
  double high_x = 0.0;
  if (xv == 0.0) {
    low_x = ((v_x - r - x0) < 0.0) ? inf_neg : inf_pos;
    high_x = ((v_x + v_s + r - x0) < 0.0) ? inf_neg : inf_pos;
  } else {
    low_x = (v_x - r - x0) / xv;
    high_x = (v_x + v_s + r - x0) / xv;
  }
  if (xv < 0.0) {
    std::swap(low_x, high_x);
  }

  double low_y = 0.0;
  double high_y = 0.0;
  if (yv == 0.0) {
    low_y = ((v_y - r - y0) < 0.0) ? inf_neg : inf_pos;
    high_y = ((v_y + v_s + r - y0) < 0.0) ? inf_neg : inf_pos;
  } else {
    low_y = (v_y - r - y0) / yv;
    high_y = (v_y + v_s + r - y0) / yv;
  }
  if (yv < 0.0) {
    std::swap(low_y, high_y);
  }

  const bool x_ok = (xv == 0.0 && v_x <= x0 + r && x0 - r <= v_x + v_s) ||
                    (low_x <= 1.0 && 1.0 <= high_x) ||
                    (low_x <= 0.0 && 0.0 <= high_x) ||
                    (0.0 <= low_x && high_x <= 1.0);
  const bool y_ok = (yv == 0.0 && v_y <= y0 + r && y0 - r <= v_y + v_s) ||
                    (low_y <= 1.0 && 1.0 <= high_y) ||
                    (low_y <= 0.0 && 0.0 <= high_y) ||
                    (0.0 <= low_y && high_y <= 1.0);
  const bool xy_ok = xv == 0.0 || yv == 0.0 ||
                     (low_y <= high_x && high_x <= high_y) ||
                     (low_y <= low_x && low_x <= high_y) ||
                     (low_x <= low_y && high_y <= high_x);
  return x_ok && y_ok && xy_ok;
}

Vector2D voxel_hash(const Vector3D& position) {
  const double x_div = std::floor(position.x / kGoodVoxelSize);
  const double y_div = std::floor(position.y / kGoodVoxelSize);
  double x = kGoodVoxelSize * x_div;
  double y = kGoodVoxelSize * y_div;
  if (position.x < 0.0) {
    x -= kGoodVoxelSize;
  }
  if (position.y < 0.0) {
    y -= kGoodVoxelSize;
  }
  return Vector2D{x, y};
}

using VoxelMap = RedBlackTree<Vector2D, std::vector<Motion>*>;

void put_into_map(VoxelMap& voxel_map,
                  std::deque<std::vector<Motion>>& buckets,
                  const Vector2D& voxel,
                  const Motion& motion) {
  auto existing = voxel_map.get(voxel);
  if (!existing.has_value()) {
    buckets.emplace_back();
    std::vector<Motion>* ptr = &buckets.back();
    voxel_map.put(voxel, ptr);
    ptr->push_back(motion);
  } else {
    existing.value()->push_back(motion);
  }
}

void recurse(VoxelMap& voxel_map,
             std::deque<std::vector<Motion>>& buckets,
             RedBlackTree<Vector2D, bool>& seen,
             const Vector2D& next_voxel,
             const Motion& motion) {
  if (!is_in_voxel(next_voxel, motion)) {
    return;
  }
  if (seen.put(next_voxel, true).value_or(false)) {
    return;
  }
  put_into_map(voxel_map, buckets, next_voxel, motion);
  recurse(voxel_map, buckets, seen, next_voxel.minus(kHorizontal), motion);
  recurse(voxel_map, buckets, seen, next_voxel.plus(kHorizontal), motion);
  recurse(voxel_map, buckets, seen, next_voxel.minus(kVertical), motion);
  recurse(voxel_map, buckets, seen, next_voxel.plus(kVertical), motion);
  recurse(voxel_map, buckets, seen,
          next_voxel.minus(kHorizontal).minus(kVertical), motion);
  recurse(voxel_map, buckets, seen,
          next_voxel.minus(kHorizontal).plus(kVertical), motion);
  recurse(voxel_map, buckets, seen,
          next_voxel.plus(kHorizontal).minus(kVertical), motion);
  recurse(voxel_map, buckets, seen,
          next_voxel.plus(kHorizontal).plus(kVertical), motion);
}

std::vector<std::vector<Motion>*> reduce_collision_set(
    const std::vector<Motion>& motions,
    std::deque<std::vector<Motion>>& buckets) {
  VoxelMap voxel_map;
  for (const auto& motion : motions) {
    RedBlackTree<Vector2D, bool> seen;
    recurse(voxel_map, buckets, seen, voxel_hash(motion.pos_one), motion);
  }
  std::vector<std::vector<Motion>*> result;
  voxel_map.for_each([&](const Vector2D&, std::vector<Motion>* list) {
    if (list->size() > 1) {
      result.push_back(list);
    }
  });
  return result;
}

class CollisionDetector {
 private:
  RedBlackTree<CallSign, Vector3D> state_;

 public:
  std::vector<Collision> handle_new_frame(const std::vector<Aircraft>& frame) {
    std::vector<Motion> motions;
    motions.reserve(frame.size());
    RedBlackTree<CallSign, bool> seen;

    for (const auto& aircraft : frame) {
      const auto old_pos = state_.put(aircraft.call_sign, aircraft.position);
      const Vector3D& new_pos = aircraft.position;
      seen.put(aircraft.call_sign, true);
      motions.push_back(
          Motion{aircraft.call_sign, old_pos.value_or(new_pos), new_pos});
    }

    std::vector<CallSign> to_remove;
    state_.for_each([&](const CallSign& key, const Vector3D&) {
      if (!seen.get(key).value_or(false)) {
        to_remove.push_back(key);
      }
    });
    for (const auto& key : to_remove) {
      state_.remove(key);
    }

    std::deque<std::vector<Motion>> buckets;
    const auto all_reduced = reduce_collision_set(motions, buckets);
    std::vector<Collision> collisions;
    for (const auto* reduced : all_reduced) {
      for (size_t i = 0; i < reduced->size(); i += 1) {
        const Motion& m1 = (*reduced)[i];
        for (size_t j = i + 1; j < reduced->size(); j += 1) {
          const Motion& m2 = (*reduced)[j];
          const auto hit = m1.find_intersection(m2);
          if (hit.has_value()) {
            collisions.push_back(Collision{m1.call_sign, m2.call_sign, *hit});
          }
        }
      }
    }
    return collisions;
  }
};

class Simulator {
 private:
  std::vector<CallSign> aircraft_;

 public:
  explicit Simulator(int32_t num_aircraft) {
    aircraft_.reserve(static_cast<size_t>(num_aircraft));
    for (int32_t i = 0; i < num_aircraft; i += 1) {
      aircraft_.push_back(CallSign{i});
    }
  }

  std::vector<Aircraft> simulate(double time) const {
    std::vector<Aircraft> frame;
    frame.reserve(aircraft_.size());
    for (size_t i = 0; i < aircraft_.size(); i += 2) {
      frame.push_back(Aircraft{
          aircraft_[i],
          Vector3D{time, std::cos(time) * 2.0 + static_cast<double>(i) * 3.0,
                   10.0}});
      frame.push_back(Aircraft{
          aircraft_[i + 1],
          Vector3D{time, std::sin(time) * 2.0 + static_cast<double>(i) * 3.0,
                   10.0}});
    }
    return frame;
  }
};

int32_t run_cd(int32_t num_aircraft) {
  constexpr int32_t kNumFrames = 200;
  Simulator simulator(num_aircraft);
  CollisionDetector detector;
  int32_t actual_collisions = 0;
  for (int32_t i = 0; i < kNumFrames; i += 1) {
    const double time = static_cast<double>(i) / 10.0;
    actual_collisions +=
        static_cast<int32_t>(detector.handle_new_frame(simulator.simulate(time))
                                 .size());
  }
  return actual_collisions;
}

}  // namespace

class CD final : public Benchmark {
 public:
  bool inner_benchmark_loop(int32_t num_aircraft) override {
    return verify_collisions(run_cd(num_aircraft), num_aircraft);
  }

  std::any benchmark() override {
    throw std::logic_error("should not be reached");
  }

  bool verify_result(std::any) override {
    throw std::logic_error("should not be reached");
  }

 private:
  static bool verify_collisions(int32_t actual, int32_t num_aircraft) {
    if (num_aircraft == 1000 || num_aircraft == 500) {
      return actual == 14484;
    }
    if (num_aircraft == 250) {
      return actual == 10830;
    }
    if (num_aircraft == 200) {
      return actual == 8655;
    }
    if (num_aircraft == 100) {
      return actual == 4305;
    }
    if (num_aircraft == 10) {
      return actual == 390;
    }
    if (num_aircraft == 2) {
      return actual == 42;
    }
    std::cerr << "No verification result for " << num_aircraft << " found; got "
              << actual << "\n";
    return false;
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<CD>("CD", argc, argv, 9, 1, 2, 100);
}
