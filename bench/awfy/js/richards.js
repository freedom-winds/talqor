'use strict';

const { Benchmark, runBenchmark } = require('./harness');

const IDLER = 0;
const WORKER = 1;
const HANDLER_A = 2;
const HANDLER_B = 3;
const DEVICE_A = 4;
const DEVICE_B = 5;
const NUM_TYPES = 6;
const DEVICE_PACKET_KIND = 0;
const WORK_PACKET_KIND = 1;
const DATA_SIZE = 4;

class Packet {
  constructor(link, identity, kind) {
    this.link = link;
    this.identity = identity;
    this.kind = kind;
    this.datum = 0;
    this.data = [0, 0, 0, 0];
  }
}

function appendPacket(packet, queueHead) {
  packet.link = null;
  if (queueHead === null) return packet;
  let mouse = queueHead;
  while (mouse.link !== null) mouse = mouse.link;
  mouse.link = packet;
  return queueHead;
}

class DeviceTaskDataRecord { constructor() { this.pending = null; } }
class HandlerTaskDataRecord {
  constructor() { this.workIn = null; this.deviceIn = null; }
  workInAdd(p) { this.workIn = appendPacket(p, this.workIn); }
  deviceInAdd(p) { this.deviceIn = appendPacket(p, this.deviceIn); }
}
class IdleTaskDataRecord { constructor() { this.control = 1; this.count = 10000; } }
class WorkerTaskDataRecord { constructor() { this.destination = HANDLER_A; this.count = 0; } }

class TaskState {
  constructor() {
    this.taskHolding = false;
    this.taskWaiting = false;
    this.packetPendingFlag = false;
  }
  packetPending() { this.packetPendingFlag = true; this.taskWaiting = false; this.taskHolding = false; return this; }
  running() { this.packetPendingFlag = false; this.taskWaiting = false; this.taskHolding = false; return this; }
  waiting() { this.packetPendingFlag = false; this.taskHolding = false; this.taskWaiting = true; return this; }
  waitingWithPacket() { this.taskHolding = false; this.taskWaiting = true; this.packetPendingFlag = true; return this; }
  isTaskHoldingOrWaiting() { return this.taskHolding || (!this.packetPendingFlag && this.taskWaiting); }
  isWaitingWithPacket() { return this.packetPendingFlag && this.taskWaiting && !this.taskHolding; }
  static withRunning() { return new TaskState().running(); }
  static withWaiting() { return new TaskState().waiting(); }
  static withWaitingWithPacket() { return new TaskState().waitingWithPacket(); }
}

class TaskControlBlock extends TaskState {
  constructor(link, identity, priority, initWork, initState, handle, fn) {
    super();
    this.link = link;
    this.identity = identity;
    this.priority = priority;
    this.input = initWork;
    this.handle = handle;
    this.fn = fn;
    this.packetPendingFlag = initState.packetPendingFlag;
    this.taskWaiting = initState.taskWaiting;
    this.taskHolding = initState.taskHolding;
  }

  addInputAndCheckPriority(packet, oldTask) {
    if (this.input === null) {
      this.input = packet;
      this.packetPendingFlag = true;
      if (this.priority > oldTask.priority) return this;
    } else {
      this.input = appendPacket(packet, this.input);
    }
    return oldTask;
  }

  runTask() {
    let message = null;
    if (this.isWaitingWithPacket()) {
      message = this.input;
      this.input = message.link;
      if (this.input === null) this.running();
      else this.packetPending();
    }
    return this.fn(message, this.handle);
  }
}

class Scheduler {
  constructor() {
    this.taskList = null;
    this.currentTask = null;
    this.currentTaskIdentity = 0;
    this.taskTable = new Array(NUM_TYPES).fill(null);
    this.queueCount = 0;
    this.holdCount = 0;
  }

  createTask(id, prio, work, state, data, fn) {
    const t = new TaskControlBlock(this.taskList, id, prio, work, state, data, fn);
    this.taskList = t;
    this.taskTable[id] = t;
  }

  createDevice(id, prio, work, st) {
    this.createTask(id, prio, work, st, new DeviceTaskDataRecord(), (workArg, d) => {
      if (workArg === null) {
        workArg = d.pending;
        if (workArg === null) return this.markWaiting();
        d.pending = null;
        return this.queuePacket(workArg);
      }
      d.pending = workArg;
      return this.holdSelf();
    });
  }

  createHandler(id, prio, work, st) {
    this.createTask(id, prio, work, st, new HandlerTaskDataRecord(), (workArg, h) => {
      if (workArg !== null) {
        if (workArg.kind === WORK_PACKET_KIND) h.workInAdd(workArg);
        else h.deviceInAdd(workArg);
      }
      const workPacket = h.workIn;
      if (workPacket === null) return this.markWaiting();
      const count = workPacket.datum;
      if (count >= DATA_SIZE) {
        h.workIn = workPacket.link;
        return this.queuePacket(workPacket);
      }
      const devicePacket = h.deviceIn;
      if (devicePacket === null) return this.markWaiting();
      h.deviceIn = devicePacket.link;
      devicePacket.datum = workPacket.data[count];
      workPacket.datum = count + 1;
      return this.queuePacket(devicePacket);
    });
  }

  createIdler(id, prio, work, st) {
    this.createTask(id, prio, work, st, new IdleTaskDataRecord(), (_workArg, idle) => {
      idle.count -= 1;
      if (idle.count === 0) return this.holdSelf();
      if ((idle.control & 1) === 0) {
        idle.control = (idle.control / 2) | 0;
        return this.release(DEVICE_A);
      }
      idle.control = ((idle.control / 2) | 0) ^ 53256;
      return this.release(DEVICE_B);
    });
  }

  createWorker(id, prio, work, st) {
    this.createTask(id, prio, work, st, new WorkerTaskDataRecord(), (workArg, w) => {
      if (workArg === null) return this.markWaiting();
      w.destination = w.destination === HANDLER_A ? HANDLER_B : HANDLER_A;
      workArg.identity = w.destination;
      workArg.datum = 0;
      for (let i = 0; i < DATA_SIZE; i += 1) {
        w.count += 1;
        if (w.count > 26) w.count = 1;
        workArg.data[i] = 65 + w.count - 1;
      }
      return this.queuePacket(workArg);
    });
  }

  findTask(id) {
    const t = this.taskTable[id];
    if (t === null) throw new Error('findTask failed');
    return t;
  }

  holdSelf() {
    this.holdCount += 1;
    this.currentTask.taskHolding = true;
    return this.currentTask.link;
  }

  queuePacket(packet) {
    const task = this.findTask(packet.identity);
    this.queueCount += 1;
    packet.link = null;
    packet.identity = this.currentTaskIdentity;
    return task.addInputAndCheckPriority(packet, this.currentTask);
  }

  release(id) {
    const task = this.findTask(id);
    task.taskHolding = false;
    return task.priority > this.currentTask.priority ? task : this.currentTask;
  }

  markWaiting() {
    this.currentTask.taskWaiting = true;
    return this.currentTask;
  }

  schedule() {
    this.currentTask = this.taskList;
    while (this.currentTask !== null) {
      if (this.currentTask.isTaskHoldingOrWaiting()) {
        this.currentTask = this.currentTask.link;
      } else {
        this.currentTaskIdentity = this.currentTask.identity;
        this.currentTask = this.currentTask.runTask();
      }
    }
  }

  start() {
    this.createIdler(IDLER, 0, null, TaskState.withRunning());
    let wkq = new Packet(null, WORKER, WORK_PACKET_KIND);
    wkq = new Packet(wkq, WORKER, WORK_PACKET_KIND);
    this.createWorker(WORKER, 1000, wkq, TaskState.withWaitingWithPacket());

    wkq = new Packet(null, DEVICE_A, DEVICE_PACKET_KIND);
    wkq = new Packet(wkq, DEVICE_A, DEVICE_PACKET_KIND);
    wkq = new Packet(wkq, DEVICE_A, DEVICE_PACKET_KIND);
    this.createHandler(HANDLER_A, 2000, wkq, TaskState.withWaitingWithPacket());

    wkq = new Packet(null, DEVICE_B, DEVICE_PACKET_KIND);
    wkq = new Packet(wkq, DEVICE_B, DEVICE_PACKET_KIND);
    wkq = new Packet(wkq, DEVICE_B, DEVICE_PACKET_KIND);
    this.createHandler(HANDLER_B, 3000, wkq, TaskState.withWaitingWithPacket());

    this.createDevice(DEVICE_A, 4000, null, TaskState.withWaiting());
    this.createDevice(DEVICE_B, 5000, null, TaskState.withWaiting());

    this.schedule();
    return this.queueCount === 23246 && this.holdCount === 9297;
  }
}

class Richards extends Benchmark {
  benchmark() { return new Scheduler().start(); }
  verifyResult(result) { return result === true; }
}

// === AWFY HARNESS ===
runBenchmark('Richards', Richards, 9, 1, 20, 1);
