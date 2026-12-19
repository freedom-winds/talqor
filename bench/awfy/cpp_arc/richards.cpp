/* AWFY C++17 ARC (shared_ptr/weak_ptr) Richards benchmark (checksum = true). */
#include <any>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

#include "harness.h"

namespace {

constexpr int32_t kIdler = 0;
constexpr int32_t kWorker = 1;
constexpr int32_t kHandlerA = 2;
constexpr int32_t kHandlerB = 3;
constexpr int32_t kDeviceA = 4;
constexpr int32_t kDeviceB = 5;
constexpr int32_t kNumTypes = 6;

constexpr int32_t kDevicePacketKind = 0;
constexpr int32_t kWorkPacketKind = 1;
constexpr int32_t kDataSize = 4;

class Packet {
 public:
  std::shared_ptr<Packet> link;
  int32_t identity;
  int32_t kind;
  int32_t datum{0};
  std::array<int32_t, kDataSize> data{{0, 0, 0, 0}};

  Packet(std::shared_ptr<Packet> l, int32_t id, int32_t k)
      : link(std::move(l)), identity(id), kind(k) {}
};

std::shared_ptr<Packet> append_packet(
    std::shared_ptr<Packet> packet,
    std::shared_ptr<Packet> queue_head) {
  packet->link.reset();
  if (!queue_head) {
    return packet;
  }
  auto mouse = queue_head;
  while (mouse->link) {
    mouse = mouse->link;
  }
  mouse->link = std::move(packet);
  return queue_head;
}

class TaskDataRecord {
 public:
  virtual ~TaskDataRecord() = default;
};

class DeviceTaskDataRecord final : public TaskDataRecord {
 public:
  std::shared_ptr<Packet> pending;
};

class HandlerTaskDataRecord final : public TaskDataRecord {
 public:
  std::shared_ptr<Packet> work_in;
  std::shared_ptr<Packet> device_in;

  void work_in_add(std::shared_ptr<Packet> packet) {
    work_in = append_packet(std::move(packet), std::move(work_in));
  }
  void device_in_add(std::shared_ptr<Packet> packet) {
    device_in = append_packet(std::move(packet), std::move(device_in));
  }
};

class IdleTaskDataRecord final : public TaskDataRecord {
 public:
  int32_t control{1};
  int32_t count{10000};
};

class WorkerTaskDataRecord final : public TaskDataRecord {
 public:
  int32_t destination{kHandlerA};
  int32_t count{0};
};

class TaskState {
 protected:
  bool task_holding_{false};
  bool task_waiting_{false};
  bool packet_pending_{false};

 public:
  bool is_packet_pending() const { return packet_pending_; }
  bool is_task_waiting() const { return task_waiting_; }
  bool is_task_holding() const { return task_holding_; }
  void set_task_holding(bool v) { task_holding_ = v; }
  void set_task_waiting(bool v) { task_waiting_ = v; }

  TaskState& packet_pending() {
    packet_pending_ = true;
    task_waiting_ = false;
    task_holding_ = false;
    return *this;
  }
  TaskState& running() {
    packet_pending_ = false;
    task_waiting_ = false;
    task_holding_ = false;
    return *this;
  }
  TaskState& waiting() {
    packet_pending_ = false;
    task_holding_ = false;
    task_waiting_ = true;
    return *this;
  }
  TaskState& waiting_with_packet() {
    task_holding_ = false;
    task_waiting_ = true;
    packet_pending_ = true;
    return *this;
  }

  bool is_task_holding_or_waiting() const {
    return task_holding_ || (!packet_pending_ && task_waiting_);
  }
  bool is_waiting_with_packet() const {
    return packet_pending_ && task_waiting_ && !task_holding_;
  }

  static TaskState with_running() {
    TaskState s;
    s.running();
    return s;
  }
  static TaskState with_waiting() {
    TaskState s;
    s.waiting();
    return s;
  }
  static TaskState with_waiting_with_packet() {
    TaskState s;
    s.waiting_with_packet();
    return s;
  }
};

class TaskControlBlock final : public TaskState,
                               public std::enable_shared_from_this<TaskControlBlock> {
 private:
  std::shared_ptr<Packet> input_;
  std::shared_ptr<TaskDataRecord> handle_;

 public:
  using ProcessFn = std::function<std::shared_ptr<TaskControlBlock>(
      std::shared_ptr<Packet>, std::shared_ptr<TaskDataRecord>)>;

  std::shared_ptr<TaskControlBlock> link;
  int32_t identity;
  int32_t priority;
  ProcessFn function;

  TaskControlBlock(
      std::shared_ptr<TaskControlBlock> lnk,
      int32_t id,
      int32_t prio,
      std::shared_ptr<Packet> init_work,
      const TaskState& init_state,
      std::shared_ptr<TaskDataRecord> private_data,
      ProcessFn fn)
      : input_(std::move(init_work)),
        handle_(std::move(private_data)),
        link(std::move(lnk)),
        identity(id),
        priority(prio),
        function(std::move(fn)) {
    packet_pending_ = init_state.is_packet_pending();
    task_waiting_ = init_state.is_task_waiting();
    task_holding_ = init_state.is_task_holding();
  }

  std::shared_ptr<TaskControlBlock> add_input_and_check_priority(
      std::shared_ptr<Packet> packet,
      std::shared_ptr<TaskControlBlock> old_task) {
    if (!input_) {
      input_ = std::move(packet);
      packet_pending_ = true;
      if (priority > old_task->priority) {
        return shared_from_this();
      }
    } else {
      input_ = append_packet(std::move(packet), std::move(input_));
    }
    return old_task;
  }

  std::shared_ptr<TaskControlBlock> run_task() {
    std::shared_ptr<Packet> message;
    if (is_waiting_with_packet()) {
      message = std::move(input_);
      input_ = message->link;
      message->link.reset();
      if (!input_) {
        running();
      } else {
        packet_pending();
      }
    }
    return function(std::move(message), handle_);
  }
};

class Scheduler {
 private:
  std::shared_ptr<TaskControlBlock> task_list_;
  std::shared_ptr<TaskControlBlock> current_task_;
  int32_t current_task_identity_{0};
  std::array<std::weak_ptr<TaskControlBlock>, kNumTypes> task_table_{};
  int32_t queue_count_{0};
  int32_t hold_count_{0};

  void create_task(
      int32_t id,
      int32_t prio,
      std::shared_ptr<Packet> work,
      const TaskState& state,
      std::shared_ptr<TaskDataRecord> data,
      TaskControlBlock::ProcessFn fn) {
    auto t = std::make_shared<TaskControlBlock>(
        task_list_, id, prio, std::move(work), state, std::move(data), std::move(fn));
    task_list_ = t;
    task_table_[static_cast<size_t>(id)] = t;
  }

  void create_device(
      int32_t id, int32_t prio, std::shared_ptr<Packet> work, const TaskState& st) {
    auto data = std::make_shared<DeviceTaskDataRecord>();
    create_task(
        id, prio, std::move(work), st, data,
        [this](std::shared_ptr<Packet> work_arg, std::shared_ptr<TaskDataRecord> rec) {
          auto* d = static_cast<DeviceTaskDataRecord*>(rec.get());
          if (!work_arg) {
            work_arg = std::move(d->pending);
            if (!work_arg) {
              return mark_waiting();
            }
            return queue_packet(std::move(work_arg));
          }
          d->pending = std::move(work_arg);
          return hold_self();
        });
  }

  void create_handler(
      int32_t id, int32_t prio, std::shared_ptr<Packet> work, const TaskState& st) {
    auto data = std::make_shared<HandlerTaskDataRecord>();
    create_task(
        id, prio, std::move(work), st, data,
        [this](std::shared_ptr<Packet> work_arg, std::shared_ptr<TaskDataRecord> rec) {
          auto* h = static_cast<HandlerTaskDataRecord*>(rec.get());
          if (work_arg) {
            if (work_arg->kind == kWorkPacketKind) {
              h->work_in_add(std::move(work_arg));
            } else {
              h->device_in_add(std::move(work_arg));
            }
          }
          auto work_packet = h->work_in;
          if (!work_packet) {
            return mark_waiting();
          }
          const int32_t count = work_packet->datum;
          if (count >= kDataSize) {
            h->work_in = work_packet->link;
            work_packet->link.reset();
            return queue_packet(std::move(work_packet));
          }
          auto device_packet = h->device_in;
          if (!device_packet) {
            return mark_waiting();
          }
          h->device_in = device_packet->link;
          device_packet->link.reset();
          device_packet->datum = work_packet->data[static_cast<size_t>(count)];
          work_packet->datum = count + 1;
          return queue_packet(std::move(device_packet));
        });
  }

  void create_idler(
      int32_t id, int32_t prio, std::shared_ptr<Packet> work, const TaskState& st) {
    auto data = std::make_shared<IdleTaskDataRecord>();
    create_task(
        id, prio, std::move(work), st, data,
        [this](std::shared_ptr<Packet>, std::shared_ptr<TaskDataRecord> rec) {
          auto* idle = static_cast<IdleTaskDataRecord*>(rec.get());
          idle->count -= 1;
          if (idle->count == 0) {
            return hold_self();
          }
          if ((idle->control & 1) == 0) {
            idle->control /= 2;
            return release(kDeviceA);
          }
          idle->control = (idle->control / 2) ^ 53256;
          return release(kDeviceB);
        });
  }

  void create_worker(
      int32_t id, int32_t prio, std::shared_ptr<Packet> work, const TaskState& st) {
    auto data = std::make_shared<WorkerTaskDataRecord>();
    create_task(
        id, prio, std::move(work), st, data,
        [this](std::shared_ptr<Packet> work_arg, std::shared_ptr<TaskDataRecord> rec) {
          if (!work_arg) {
            return mark_waiting();
          }
          auto* w = static_cast<WorkerTaskDataRecord*>(rec.get());
          w->destination = (w->destination == kHandlerA) ? kHandlerB : kHandlerA;
          work_arg->identity = w->destination;
          work_arg->datum = 0;
          for (int32_t i = 0; i < kDataSize; i += 1) {
            w->count += 1;
            if (w->count > 26) {
              w->count = 1;
            }
            work_arg->data[static_cast<size_t>(i)] = 65 + w->count - 1;
          }
          return queue_packet(std::move(work_arg));
        });
  }

  std::shared_ptr<TaskControlBlock> find_task(int32_t id) const {
    auto t = task_table_[static_cast<size_t>(id)].lock();
    if (!t) {
      throw std::runtime_error("find_task failed");
    }
    return t;
  }

  std::shared_ptr<TaskControlBlock> hold_self() {
    hold_count_ += 1;
    current_task_->set_task_holding(true);
    return current_task_->link;
  }

  std::shared_ptr<TaskControlBlock> queue_packet(std::shared_ptr<Packet> packet) {
    auto task = find_task(packet->identity);
    queue_count_ += 1;
    packet->link.reset();
    packet->identity = current_task_identity_;
    return task->add_input_and_check_priority(std::move(packet), current_task_);
  }

  std::shared_ptr<TaskControlBlock> release(int32_t id) {
    auto task = find_task(id);
    task->set_task_holding(false);
    return (task->priority > current_task_->priority) ? task : current_task_;
  }

  std::shared_ptr<TaskControlBlock> mark_waiting() {
    current_task_->set_task_waiting(true);
    return current_task_;
  }

  void schedule() {
    current_task_ = task_list_;
    while (current_task_) {
      if (current_task_->is_task_holding_or_waiting()) {
        current_task_ = current_task_->link;
      } else {
        current_task_identity_ = current_task_->identity;
        current_task_ = current_task_->run_task();
      }
    }
  }

 public:
  bool start() {
    create_idler(kIdler, 0, nullptr, TaskState::with_running());
    auto wkq = std::make_shared<Packet>(nullptr, kWorker, kWorkPacketKind);
    wkq = std::make_shared<Packet>(wkq, kWorker, kWorkPacketKind);
    create_worker(kWorker, 1000, wkq, TaskState::with_waiting_with_packet());

    wkq = std::make_shared<Packet>(nullptr, kDeviceA, kDevicePacketKind);
    wkq = std::make_shared<Packet>(wkq, kDeviceA, kDevicePacketKind);
    wkq = std::make_shared<Packet>(wkq, kDeviceA, kDevicePacketKind);
    create_handler(kHandlerA, 2000, wkq, TaskState::with_waiting_with_packet());

    wkq = std::make_shared<Packet>(nullptr, kDeviceB, kDevicePacketKind);
    wkq = std::make_shared<Packet>(wkq, kDeviceB, kDevicePacketKind);
    wkq = std::make_shared<Packet>(wkq, kDeviceB, kDevicePacketKind);
    create_handler(kHandlerB, 3000, wkq, TaskState::with_waiting_with_packet());

    create_device(kDeviceA, 4000, nullptr, TaskState::with_waiting());
    create_device(kDeviceB, 5000, nullptr, TaskState::with_waiting());

    schedule();
    return queue_count_ == 23246 && hold_count_ == 9297;
  }
};

}  // namespace

class Richards final : public Benchmark {
 public:
  std::any benchmark() override { return Scheduler().start(); }

  bool verify_result(std::any result) override {
    return std::any_cast<bool>(result);
  }
};

// === AWFY HARNESS ===
int main(int argc, char** argv) {
  return awfy::run_benchmark<Richards>("Richards", argc, argv, 9, 1, 20, 1);
}
