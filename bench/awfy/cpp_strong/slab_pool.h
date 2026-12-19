#pragma once

#include <cstddef>
#include <cstdint>
#include <new>

namespace awfy_strong {

// General-purpose bounded thread-local size-class freelist slab allocator
// analogous to Talqor's runtime slab allocator (16..256 B size classes, 16-byte
// alignment, 64 KB slab pages, genuine per-object alloc AND free pushback to
// the freelist — NO bump-reset cheating).
class SlabPool {
 private:
  struct FreeNode {
    FreeNode* next;
  };

  struct SlabPage {
    SlabPage* next;
    size_t offset;
    alignas(16) uint8_t data[65536];
  };

  static constexpr size_t kClassCount = 16;  // 16, 32, ..., 256 bytes
  static constexpr size_t kMaxClassBytes = kClassCount * 16;

  FreeNode* freelists_[kClassCount]{};
  SlabPage* pages_{nullptr};

  static constexpr size_t class_index(size_t bytes) noexcept {
    if (bytes <= 16) return 0;
    return ((bytes - 1) >> 4);
  }

  static constexpr size_t class_size(size_t idx) noexcept {
    return (idx + 1) * 16;
  }

  void* refill(size_t sz) {
    if (pages_ == nullptr || pages_->offset + sz > sizeof(pages_->data)) {
      auto* page = new SlabPage();
      page->next = pages_;
      page->offset = 0;
      pages_ = page;
    }
    void* ptr = pages_->data + pages_->offset;
    pages_->offset += sz;
    return ptr;
  }

 public:
  SlabPool() = default;
  SlabPool(const SlabPool&) = delete;
  SlabPool& operator=(const SlabPool&) = delete;

  ~SlabPool() {
    SlabPage* p = pages_;
    while (p != nullptr) {
      SlabPage* nxt = p->next;
      delete p;
      p = nxt;
    }
  }

  void* allocate(size_t bytes) {
    const size_t aligned = bytes == 0 ? 16 : bytes;
    if (aligned > kMaxClassBytes) {
      return ::operator new(aligned);
    }
    const size_t idx = class_index(aligned);
    FreeNode* node = freelists_[idx];
    if (node != nullptr) {
      freelists_[idx] = node->next;
      return node;
    }
    return refill(class_size(idx));
  }

  void deallocate(void* ptr, size_t bytes) noexcept {
    if (ptr == nullptr) return;
    const size_t aligned = bytes == 0 ? 16 : bytes;
    if (aligned > kMaxClassBytes) {
      ::operator delete(ptr);
      return;
    }
    const size_t idx = class_index(aligned);
    auto* node = static_cast<FreeNode*>(ptr);
    node->next = freelists_[idx];
    freelists_[idx] = node;
  }
};

inline SlabPool& thread_slab_pool() noexcept {
  thread_local SlabPool pool;
  return pool;
}

}  // namespace awfy_strong
