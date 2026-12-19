package awfy;

public final class Richards extends Harness.Benchmark {
  private static final int IDLER = 0;
  private static final int WORKER = 1;
  private static final int HANDLER_A = 2;
  private static final int HANDLER_B = 3;
  private static final int DEVICE_A = 4;
  private static final int DEVICE_B = 5;
  private static final int NUM_TYPES = 6;

  private static final int DEVICE_PACKET_KIND = 0;
  private static final int WORK_PACKET_KIND = 1;
  private static final int DATA_SIZE = 4;

  private static final class Packet {
    Packet link;
    int identity;
    final int kind;
    int datum;
    final int[] data = new int[DATA_SIZE];

    Packet(Packet l, int id, int k) {
      this.link = l;
      this.identity = id;
      this.kind = k;
    }
  }

  private static Packet appendPacket(Packet packet, Packet queueHead) {
    packet.link = null;
    if (queueHead == null) {
      return packet;
    }
    Packet mouse = queueHead;
    while (mouse.link != null) {
      mouse = mouse.link;
    }
    mouse.link = packet;
    return queueHead;
  }

  private static abstract class TaskDataRecord {}

  private static final class DeviceTaskDataRecord extends TaskDataRecord {
    Packet pending;
  }

  private static final class HandlerTaskDataRecord extends TaskDataRecord {
    Packet workIn;
    Packet deviceIn;

    void workInAdd(Packet packet) {
      workIn = appendPacket(packet, workIn);
    }

    void deviceInAdd(Packet packet) {
      deviceIn = appendPacket(packet, deviceIn);
    }
  }

  private static final class IdleTaskDataRecord extends TaskDataRecord {
    int control = 1;
    int count = 10000;
  }

  private static final class WorkerTaskDataRecord extends TaskDataRecord {
    int destination = HANDLER_A;
    int count;
  }

  private static class TaskState {
    protected boolean taskHolding;
    protected boolean taskWaiting;
    protected boolean packetPending;

    boolean isPacketPending() { return packetPending; }
    boolean isTaskWaiting() { return taskWaiting; }
    boolean isTaskHolding() { return taskHolding; }
    void setTaskHolding(boolean v) { taskHolding = v; }
    void setTaskWaiting(boolean v) { taskWaiting = v; }

    TaskState packetPending() {
      packetPending = true;
      taskWaiting = false;
      taskHolding = false;
      return this;
    }

    TaskState running() {
      packetPending = false;
      taskWaiting = false;
      taskHolding = false;
      return this;
    }

    TaskState waiting() {
      packetPending = false;
      taskHolding = false;
      taskWaiting = true;
      return this;
    }

    TaskState waitingWithPacket() {
      taskHolding = false;
      taskWaiting = true;
      packetPending = true;
      return this;
    }

    boolean isTaskHoldingOrWaiting() {
      return taskHolding || (!packetPending && taskWaiting);
    }

    boolean isWaitingWithPacket() {
      return packetPending && taskWaiting && !taskHolding;
    }

    static TaskState withRunning() {
      TaskState s = new TaskState();
      s.running();
      return s;
    }

    static TaskState withWaiting() {
      TaskState s = new TaskState();
      s.waiting();
      return s;
    }

    static TaskState withWaitingWithPacket() {
      TaskState s = new TaskState();
      s.waitingWithPacket();
      return s;
    }
  }

  @FunctionalInterface
  private interface ProcessFunction {
    TaskControlBlock apply(Packet work, TaskDataRecord data);
  }

  private static final class TaskControlBlock extends TaskState {
    private Packet input;
    private final TaskDataRecord handle;

    final TaskControlBlock link;
    final int identity;
    final int priority;
    final ProcessFunction function;

    TaskControlBlock(
        TaskControlBlock lnk,
        int id,
        int prio,
        Packet initWork,
        TaskState initState,
        TaskDataRecord privateData,
        ProcessFunction fn) {
      this.input = initWork;
      this.handle = privateData;
      this.link = lnk;
      this.identity = id;
      this.priority = prio;
      this.function = fn;
      this.packetPending = initState.isPacketPending();
      this.taskWaiting = initState.isTaskWaiting();
      this.taskHolding = initState.isTaskHolding();
    }

    TaskControlBlock addInputAndCheckPriority(Packet packet, TaskControlBlock oldTask) {
      if (input == null) {
        input = packet;
        packetPending = true;
        if (priority > oldTask.priority) {
          return this;
        }
      } else {
        input = appendPacket(packet, input);
      }
      return oldTask;
    }

    TaskControlBlock runTask() {
      Packet message = null;
      if (isWaitingWithPacket()) {
        message = input;
        input = message.link;
        if (input == null) {
          running();
        } else {
          packetPending();
        }
      }
      return function.apply(message, handle);
    }
  }

  private static final class Scheduler {
    private TaskControlBlock taskList;
    private TaskControlBlock currentTask;
    private int currentTaskIdentity;
    private final TaskControlBlock[] taskTable = new TaskControlBlock[NUM_TYPES];
    private int queueCount;
    private int holdCount;

    private void createTask(
        int id,
        int prio,
        Packet work,
        TaskState state,
        TaskDataRecord data,
        ProcessFunction fn) {
      TaskControlBlock t = new TaskControlBlock(taskList, id, prio, work, state, data, fn);
      taskList = t;
      taskTable[id] = t;
    }

    private void createDevice(int id, int prio, Packet work, TaskState st) {
      DeviceTaskDataRecord data = new DeviceTaskDataRecord();
      createTask(id, prio, work, st, data, (workArg, rec) -> {
        DeviceTaskDataRecord d = (DeviceTaskDataRecord) rec;
        if (workArg == null) {
          workArg = d.pending;
          if (workArg == null) {
            return markWaiting();
          }
          d.pending = null;
          return queuePacket(workArg);
        }
        d.pending = workArg;
        return holdSelf();
      });
    }

    private void createHandler(int id, int prio, Packet work, TaskState st) {
      HandlerTaskDataRecord data = new HandlerTaskDataRecord();
      createTask(id, prio, work, st, data, (workArg, rec) -> {
        HandlerTaskDataRecord h = (HandlerTaskDataRecord) rec;
        if (workArg != null) {
          if (workArg.kind == WORK_PACKET_KIND) {
            h.workInAdd(workArg);
          } else {
            h.deviceInAdd(workArg);
          }
        }
        Packet workPacket = h.workIn;
        if (workPacket == null) {
          return markWaiting();
        }
        int count = workPacket.datum;
        if (count >= DATA_SIZE) {
          h.workIn = workPacket.link;
          return queuePacket(workPacket);
        }
        Packet devicePacket = h.deviceIn;
        if (devicePacket == null) {
          return markWaiting();
        }
        h.deviceIn = devicePacket.link;
        devicePacket.datum = workPacket.data[count];
        workPacket.datum = count + 1;
        return queuePacket(devicePacket);
      });
    }

    private void createIdler(int id, int prio, Packet work, TaskState st) {
      IdleTaskDataRecord data = new IdleTaskDataRecord();
      createTask(id, prio, work, st, data, (workArg, rec) -> {
        IdleTaskDataRecord idle = (IdleTaskDataRecord) rec;
        idle.count -= 1;
        if (idle.count == 0) {
          return holdSelf();
        }
        if ((idle.control & 1) == 0) {
          idle.control /= 2;
          return release(DEVICE_A);
        }
        idle.control = (idle.control / 2) ^ 53256;
        return release(DEVICE_B);
      });
    }

    private void createWorker(int id, int prio, Packet work, TaskState st) {
      WorkerTaskDataRecord data = new WorkerTaskDataRecord();
      createTask(id, prio, work, st, data, (workArg, rec) -> {
        if (workArg == null) {
          return markWaiting();
        }
        WorkerTaskDataRecord w = (WorkerTaskDataRecord) rec;
        w.destination = (w.destination == HANDLER_A) ? HANDLER_B : HANDLER_A;
        workArg.identity = w.destination;
        workArg.datum = 0;
        for (int i = 0; i < DATA_SIZE; i += 1) {
          w.count += 1;
          if (w.count > 26) {
            w.count = 1;
          }
          workArg.data[i] = 65 + w.count - 1;
        }
        return queuePacket(workArg);
      });
    }

    private TaskControlBlock findTask(int id) {
      TaskControlBlock t = taskTable[id];
      if (t == null) {
        throw new RuntimeException("findTask failed");
      }
      return t;
    }

    private TaskControlBlock holdSelf() {
      holdCount += 1;
      currentTask.setTaskHolding(true);
      return currentTask.link;
    }

    private TaskControlBlock queuePacket(Packet packet) {
      TaskControlBlock task = findTask(packet.identity);
      queueCount += 1;
      packet.link = null;
      packet.identity = currentTaskIdentity;
      return task.addInputAndCheckPriority(packet, currentTask);
    }

    private TaskControlBlock release(int id) {
      TaskControlBlock task = findTask(id);
      task.setTaskHolding(false);
      return (task.priority > currentTask.priority) ? task : currentTask;
    }

    private TaskControlBlock markWaiting() {
      currentTask.setTaskWaiting(true);
      return currentTask;
    }

    private void schedule() {
      currentTask = taskList;
      while (currentTask != null) {
        if (currentTask.isTaskHoldingOrWaiting()) {
          currentTask = currentTask.link;
        } else {
          currentTaskIdentity = currentTask.identity;
          currentTask = currentTask.runTask();
        }
      }
    }

    boolean start() {
      createIdler(IDLER, 0, null, TaskState.withRunning());
      Packet wkq = new Packet(null, WORKER, WORK_PACKET_KIND);
      wkq = new Packet(wkq, WORKER, WORK_PACKET_KIND);
      createWorker(WORKER, 1000, wkq, TaskState.withWaitingWithPacket());

      wkq = new Packet(null, DEVICE_A, DEVICE_PACKET_KIND);
      wkq = new Packet(wkq, DEVICE_A, DEVICE_PACKET_KIND);
      wkq = new Packet(wkq, DEVICE_A, DEVICE_PACKET_KIND);
      createHandler(HANDLER_A, 2000, wkq, TaskState.withWaitingWithPacket());

      wkq = new Packet(null, DEVICE_B, DEVICE_PACKET_KIND);
      wkq = new Packet(wkq, DEVICE_B, DEVICE_PACKET_KIND);
      wkq = new Packet(wkq, DEVICE_B, DEVICE_PACKET_KIND);
      createHandler(HANDLER_B, 3000, wkq, TaskState.withWaitingWithPacket());

      createDevice(DEVICE_A, 4000, null, TaskState.withWaiting());
      createDevice(DEVICE_B, 5000, null, TaskState.withWaiting());

      schedule();
      return queueCount == 23246 && holdCount == 9297;
    }
  }

  @Override
  public Object benchmark() {
    return new Scheduler().start();
  }

  @Override
  public boolean verifyResult(Object result) {
    return ((Boolean) result).booleanValue();
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Richards", new Richards(), args, 9, 1, 20, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
