/* Official AWFY C++17 Richards benchmark (queue_count=23246, hold_count=9297; checksum = true). */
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
  Packet* link;
  int32_t identity;
  int32_t kind;
  int32_t datum{0};
  std::array<int32_t, kDataSize> data{{0, 0, 0, 0}};

  Packet(Packet* l, int32_t id, int32_t k)
      : link(l), identity(id), kind(k) {}
};

Packet* append_packet(Packet* packet, Packet* queue_head) {
  packet->link = nullptr;
  if (queue_head == nullptr) {
    return packet;
  }
  Packet* mouse = queue_head;
  while (mouse->link != nullptr) {
    mouse = mouse->link;
  }
  mouse->link = packet;
  return queue_head;
}

class TaskDataRecord {
 public:
  virtual ~TaskDataRecord() = default;
};

class DeviceTaskDataRecord final : public TaskDataRecord {
 public:
  Packet* pending{nullptr};
};

class HandlerTaskDataRecord final : public TaskDataRecord {
 public:
  Packet* work_in{nullptr};
  Packet* device_in{nullptr};

  void work_in_add(Packet* packet) { work_in = append_packet(packet, work_in); }
  void device_in_add(Packet* packet) {
    device_in = append_packet(packet, device_in);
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

class TaskControlBlock final : public TaskState {
 private:
  Packet* input_;
  TaskDataRecord* handle_;

 public:
  using ProcessFn = std::function<TaskControlBlock*(Packet*, TaskDataRecord*)>;

  TaskControlBlock* link;
  int32_t identity;
  int32_t priority;
  ProcessFn function;

  TaskControlBlock(TaskControlBlock* lnk,
                   int32_t id,
                   int32_t prio,
                   Packet* init_work,
                   const TaskState& init_state,
                   TaskDataRecord* private_data,
                   ProcessFn fn)
      : input_(init_work),
        handle_(private_data),
        link(lnk),
        identity(id),
        priority(prio),
        function(std::move(fn)) {
    packet_pending_ = init_state.is_packet_pending();
    task_waiting_ = init_state.is_task_waiting();
    task_holding_ = init_state.is_task_holding();
  }

  TaskControlBlock* add_input_and_check_priority(Packet* packet,
                                                 TaskControlBlock* old_task) {
    if (input_ == nullptr) {
      input_ = packet;
      packet_pending_ = true;
      if (priority > old_task->priority) {
        return this;
      }
    } else {
      input_ = append_packet(packet, input_);
    }
    return old_task;
  }

  TaskControlBlock* run_task() {
    Packet* message = nullptr;
    if (is_waiting_with_packet()) {
      message = input_;
      input_ = message->link;
      if (input_ == nullptr) {
        running();
      } else {
        packet_pending();
      }
    }
    return function(message, handle_);
  }
};

class Scheduler {
 private:
  TaskControlBlock* task_list_{nullptr};
  TaskControlBlock* current_task_{nullptr};
  int32_t current_task_identity_{0};
  std::array<TaskControlBlock*, kNumTypes> task_table_{{}};
  int32_t queue_count_{0};
  int32_t hold_count_{0};

  std::vector<std::unique_ptr<Packet>> owned_packets_;
  std::vector<std::unique_ptr<TaskDataRecord>> owned_data_;
  std::vector<std::unique_ptr<TaskControlBlock>> owned_tasks_;

  Packet* create_packet(Packet* link, int32_t id, int32_t kind) {
    owned_packets_.push_back(std::make_unique<Packet>(link, id, kind));
    return owned_packets_.back().get();
  }

  void create_task(int32_t id,
                   int32_t prio,
                   Packet* work,
                   const TaskState& state,
                   TaskDataRecord* data,
                   TaskControlBlock::ProcessFn fn) {
    owned_tasks_.push_back(std::make_unique<TaskControlBlock>(
        task_list_, id, prio, work, state, data, std::move(fn)));
    TaskControlBlock* t = owned_tasks_.back().get();
    task_list_ = t;
    task_table_[static_cast<size_t>(id)] = t;
  }

  void create_device(int32_t id, int32_t prio, Packet* work, const TaskState& st) {
    owned_data_.push_back(std::make_unique<DeviceTaskDataRecord>());
    TaskDataRecord* data = owned_data_.back().get();
    create_task(id, prio, work, st, data, [this](Packet* work_arg, TaskDataRecord* rec) {
      auto* d = static_cast<DeviceTaskDataRecord*>(rec);
      if (work_arg == nullptr) {
        work_arg = d->pending;
        if (work_arg == nullptr) {
          return mark_waiting();
        }
        d->pending = nullptr;
        return queue_packet(work_arg);
      }
      d->pending = work_arg;
      return hold_self();
    });
  }

  void create_handler(int32_t id, int32_t prio, Packet* work, const TaskState& st) {
    owned_data_.push_back(std::make_unique<HandlerTaskDataRecord>());
    TaskDataRecord* data = owned_data_.back().get();
    create_task(id, prio, work, st, data, [this](Packet* work_arg, TaskDataRecord* rec) {
      auto* h = static_cast<HandlerTaskDataRecord*>(rec);
      if (work_arg != nullptr) {
        if (work_arg->kind == kWorkPacketKind) {
          h->work_in_add(work_arg);
        } else {
          h->device_in_add(work_arg);
        }
      }
      Packet* work_packet = h->work_in;
      if (work_packet == nullptr) {
        return mark_waiting();
      }
      const int32_t count = work_packet->datum;
      if (count >= kDataSize) {
        h->work_in = work_packet->link;
        return queue_packet(work_packet);
      }
      Packet* device_packet = h->device_in;
      if (device_packet == nullptr) {
        return mark_waiting();
      }
      h->device_in = device_packet->link;
      device_packet->datum = work_packet->data[static_cast<size_t>(count)];
      work_packet->datum = count + 1;
      return queue_packet(device_packet);
    });
  }

  void create_idler(int32_t id, int32_t prio, Packet* work, const TaskState& st) {
    owned_data_.push_back(std::make_unique<IdleTaskDataRecord>());
    TaskDataRecord* data = owned_data_.back().get();
    create_task(id, prio, work, st, data, [this](Packet*, TaskDataRecord* rec) {
      auto* idle = static_cast<IdleTaskDataRecord*>(rec);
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

  void create_worker(int32_t id, int32_t prio, Packet* work, const TaskState& st) {
    owned_data_.push_back(std::make_unique<WorkerTaskDataRecord>());
    TaskDataRecord* data = owned_data_.back().get();
    create_task(id, prio, work, st, data, [this](Packet* work_arg, TaskDataRecord* rec) {
      if (work_arg == nullptr) {
        return mark_waiting();
      }
      auto* w = static_cast<WorkerTaskDataRecord*>(rec);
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
      return queue_packet(work_arg);
    });
  }

  TaskControlBlock* find_task(int32_t id) const {
    TaskControlBlock* t = task_table_[static_cast<size_t>(id)];
    if (t == nullptr) {
      throw std::runtime_error("find_task failed");
    }
    return t;
  }

  TaskControlBlock* hold_self() {
    hold_count_ += 1;
    current_task_->set_task_holding(true);
    return current_task_->link;
  }

  TaskControlBlock* queue_packet(Packet* packet) {
    TaskControlBlock* task = find_task(packet->identity);
    queue_count_ += 1;
    packet->link = nullptr;
    packet->identity = current_task_identity_;
    return task->add_input_and_check_priority(packet, current_task_);
  }

  TaskControlBlock* release(int32_t id) {
    TaskControlBlock* task = find_task(id);
    task->set_task_holding(false);
    return (task->priority > current_task_->priority) ? task : current_task_;
  }

  TaskControlBlock* mark_waiting() {
    current_task_->set_task_waiting(true);
    return current_task_;
  }

  void schedule() {
    current_task_ = task_list_;
    while (current_task_ != nullptr) {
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
    Packet* wkq = create_packet(nullptr, kWorker, kWorkPacketKind);
    wkq = create_packet(wkq, kWorker, kWorkPacketKind);
    create_worker(kWorker, 1000, wkq, TaskState::with_waiting_with_packet());

    wkq = create_packet(nullptr, kDeviceA, kDevicePacketKind);
    wkq = create_packet(wkq, kDeviceA, kDevicePacketKind);
    wkq = create_packet(wkq, kDeviceA, kDevicePacketKind);
    create_handler(kHandlerA, 2000, wkq, TaskState::with_waiting_with_packet());

    wkq = create_packet(nullptr, kDeviceB, kDevicePacketKind);
    wkq = create_packet(wkq, kDeviceB, kDevicePacketKind);
    wkq = create_packet(wkq, kDeviceB, kDevicePacketKind);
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
