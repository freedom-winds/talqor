# Linux Nim ORC Richards benchmark (matches bench/awfy/talqor/richards.tq).
# queue_count=23246, hold_count=9297 -> checksum = 23246 * 100000 + 9297 = 2324609297.
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}` pragma.
import harness

const
  Idler = 0
  Worker = 1
  HandlerA = 2
  HandlerB = 3
  DeviceA = 4
  DeviceB = 5
  NumTypes = 6

  DevicePacketKind = 0
  WorkPacketKind = 1
  DataSize = 4

type
  Packet = ref object
    link: Packet
    identity: int
    kind: int
    datum: int
    data: seq[int]

  DeviceData = ref object
    pending: Packet

  HandlerData = ref object
    workIn: Packet
    deviceIn: Packet

  IdleData = ref object
    control: int
    count: int

  WorkerData = ref object
    destination: int
    count: int

  TaskControlBlock = ref object
    link: TaskControlBlock
    identity: int
    priority: int
    input: Packet
    taskHolding: bool
    taskWaiting: bool
    packetPending: bool
    fn: proc(workArg: Packet): TaskControlBlock {.closure.}

  Scheduler = ref object
    taskList: TaskControlBlock
    currentTask: TaskControlBlock
    currentTaskIdentity: int
    taskTable: seq[TaskControlBlock]
    queueCount: int
    holdCount: int

proc appendPacket(packet: Packet, queueHead: Packet): Packet =
  packet.link = nil
  if queueHead.isNil:
    return packet
  var mouse = queueHead
  while true:
    let nxt = mouse.link
    if nxt.isNil:
      break
    mouse = nxt
  mouse.link = packet
  return queueHead

proc workInAdd(self: HandlerData, packet: Packet) =
  self.workIn = appendPacket(packet, self.workIn)

proc deviceInAdd(self: HandlerData, packet: Packet) =
  self.deviceIn = appendPacket(packet, self.deviceIn)

proc isHoldingOrWaiting(self: TaskControlBlock): bool =
  return self.taskHolding or (not self.packetPending and self.taskWaiting)

proc isWaitingWithPacket(self: TaskControlBlock): bool =
  return self.packetPending and self.taskWaiting and not self.taskHolding

proc addInputAndCheckPriority(self: TaskControlBlock, packet: Packet, oldTask: TaskControlBlock): TaskControlBlock =
  if self.input.isNil:
    self.input = packet
    self.packetPending = true
    if self.priority > oldTask.priority:
      return self
  else:
    self.input = appendPacket(packet, self.input)
  return oldTask

proc runTask(self: TaskControlBlock): TaskControlBlock =
  var message: Packet = nil
  if self.isWaitingWithPacket():
    let cur = self.input
    if not cur.isNil:
      message = cur
      self.input = cur.link
      if self.input.isNil:
        self.packetPending = false
        self.taskWaiting = false
        self.taskHolding = false
      else:
        self.packetPending = true
        self.taskWaiting = false
        self.taskHolding = false
  return self.fn(message)

proc holdSelf(self: Scheduler): TaskControlBlock =
  let cur = self.currentTask
  if cur.isNil:
    return nil
  self.holdCount += 1
  cur.taskHolding = true
  return cur.link

proc markWaiting(self: Scheduler): TaskControlBlock =
  let cur = self.currentTask
  if cur.isNil:
    return nil
  cur.taskWaiting = true
  return cur

proc queuePacket(self: Scheduler, packet: Packet): TaskControlBlock =
  let cur = self.currentTask
  let task = self.taskTable[packet.identity]
  if cur.isNil or task.isNil:
    quit("find_task failed", 1)
  self.queueCount += 1
  packet.link = nil
  packet.identity = self.currentTaskIdentity
  return task.addInputAndCheckPriority(packet, cur)

proc release(self: Scheduler, id: int): TaskControlBlock =
  let cur = self.currentTask
  let task = self.taskTable[id]
  if cur.isNil or task.isNil:
    quit("find_task failed", 1)
  task.taskHolding = false
  if task.priority > cur.priority:
    return task
  return cur

proc createTask(
  self: Scheduler,
  id: int,
  prio: int,
  work: Packet,
  holding: bool,
  waiting: bool,
  pending: bool,
  cb: proc(workArg: Packet): TaskControlBlock {.closure.}
) =
  let t = TaskControlBlock(
    link: self.taskList,
    identity: id,
    priority: prio,
    input: work,
    taskHolding: holding,
    taskWaiting: waiting,
    packetPending: pending,
    fn: cb,
  )
  self.taskList = t
  self.taskTable[id] = t

proc createDevice(self: Scheduler, id: int, prio: int) =
  let data = DeviceData(pending: nil)
  self.createTask(id, prio, nil, false, true, false, proc(workArg: Packet): TaskControlBlock =
    if workArg.isNil:
      let pend = data.pending
      if pend.isNil:
        return self.markWaiting()
      data.pending = nil
      return self.queuePacket(pend)
    data.pending = workArg
    return self.holdSelf()
  )

proc createHandler(self: Scheduler, id: int, prio: int, work: Packet) =
  let data = HandlerData(workIn: nil, deviceIn: nil)
  self.createTask(id, prio, work, false, true, true, proc(workArg: Packet): TaskControlBlock =
    if not workArg.isNil:
      if workArg.kind == WorkPacketKind:
        data.workInAdd(workArg)
      else:
        data.deviceInAdd(workArg)
    let wp = data.workIn
    if wp.isNil:
      return self.markWaiting()
    let count = wp.datum
    if count >= DataSize:
      data.workIn = wp.link
      return self.queuePacket(wp)
    let dp = data.deviceIn
    if dp.isNil:
      return self.markWaiting()
    data.deviceIn = dp.link
    dp.datum = wp.data[count]
    wp.datum = count + 1
    return self.queuePacket(dp)
  )

proc createIdler(self: Scheduler, id: int, prio: int) =
  let data = IdleData(control: 1, count: 10000)
  self.createTask(id, prio, nil, false, false, false, proc(workUnused: Packet): TaskControlBlock =
    data.count -= 1
    if data.count == 0:
      return self.holdSelf()
    if (data.control and 1) == 0:
      data.control = data.control div 2
      return self.release(DeviceA)
    data.control = (data.control div 2) xor 53256
    return self.release(DeviceB)
  )

proc createWorker(self: Scheduler, id: int, prio: int, work: Packet) =
  let data = WorkerData(destination: HandlerA, count: 0)
  self.createTask(id, prio, work, false, true, true, proc(workArg: Packet): TaskControlBlock =
    if workArg.isNil:
      return self.markWaiting()
    if data.destination == HandlerA:
      data.destination = HandlerB
    else:
      data.destination = HandlerA
    workArg.identity = data.destination
    workArg.datum = 0
    for i in 0 ..< DataSize:
      data.count += 1
      if data.count > 26:
        data.count = 1
      workArg.data[i] = 65 + data.count - 1
    return self.queuePacket(workArg)
  )

proc newPacket(link: Packet, identity: int, kind: int): Packet =
  Packet(link: link, identity: identity, kind: kind, datum: 0, data: newSeq[int](DataSize))

proc start(self: Scheduler): int64 =
  self.createIdler(Idler, 0)
  var wkq = newPacket(nil, Worker, WorkPacketKind)
  wkq = newPacket(wkq, Worker, WorkPacketKind)
  self.createWorker(Worker, 1000, wkq)

  wkq = newPacket(nil, DeviceA, DevicePacketKind)
  wkq = newPacket(wkq, DeviceA, DevicePacketKind)
  wkq = newPacket(wkq, DeviceA, DevicePacketKind)
  self.createHandler(HandlerA, 2000, wkq)

  wkq = newPacket(nil, DeviceB, DevicePacketKind)
  wkq = newPacket(wkq, DeviceB, DevicePacketKind)
  wkq = newPacket(wkq, DeviceB, DevicePacketKind)
  self.createHandler(HandlerB, 3000, wkq)

  self.createDevice(DeviceA, 4000)
  self.createDevice(DeviceB, 5000)

  self.currentTask = self.taskList
  while true:
    let cur = self.currentTask
    if cur.isNil:
      break
    if cur.isHoldingOrWaiting():
      self.currentTask = cur.link
    else:
      self.currentTaskIdentity = cur.identity
      self.currentTask = cur.runTask()

  if self.queueCount != 23246 or self.holdCount != 9297:
    quit("Checksum mismatch in Richards: q=" & $self.queueCount & " h=" & $self.holdCount, 1)
  return self.queueCount.int64 * 100000'i64 + self.holdCount.int64

proc benchmark(): int64 =
  let sched = Scheduler(taskTable: newSeq[TaskControlBlock](NumTypes))
  return sched.start()

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let batch = argOrDefault(3, 20)
  var last = 0'i64

  for w in 0 ..< warmup:
    for b in 0 ..< batch:
      discard benchmark()
    GC_fullCollect()

  for s in 0 ..< samples:
    let t0 = nowNs()
    for b in 0 ..< batch:
      last = benchmark()
    GC_fullCollect()
    let t1 = nowNs()
    reportSample(t1 - t0, batch)

  reportResult(samples, batch, 1, last)

main()
