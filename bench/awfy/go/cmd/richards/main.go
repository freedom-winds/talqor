package main

import (
	"os"

	"awfy/internal/harness"
)

const (
	idIdler    = 0
	idWorker   = 1
	idHandlerA = 2
	idHandlerB = 3
	idDeviceA  = 4
	idDeviceB  = 5
	numTypes   = 6

	devicePacketKind = 0
	workPacketKind   = 1
	dataSize         = 4
)

type packet struct {
	link     *packet
	identity int32
	kind     int32
	datum    int32
	data     [dataSize]int32
}

func appendPacket(p, queueHead *packet) *packet {
	p.link = nil
	if queueHead == nil {
		return p
	}
	mouse := queueHead
	for mouse.link != nil {
		mouse = mouse.link
	}
	mouse.link = p
	return queueHead
}

type taskDataRecord interface{}

type deviceTaskDataRecord struct {
	pending *packet
}

type handlerTaskDataRecord struct {
	workIn   *packet
	deviceIn *packet
}

func (h *handlerTaskDataRecord) workInAdd(p *packet)   { h.workIn = appendPacket(p, h.workIn) }
func (h *handlerTaskDataRecord) deviceInAdd(p *packet) { h.deviceIn = appendPacket(p, h.deviceIn) }

type idleTaskDataRecord struct {
	control int32
	count   int32
}

type workerTaskDataRecord struct {
	destination int32
	count       int32
}

type taskState struct {
	taskHolding   bool
	taskWaiting   bool
	packetPending bool
}

func (s *taskState) setPacketPending() *taskState {
	s.packetPending = true
	s.taskWaiting = false
	s.taskHolding = false
	return s
}

func (s *taskState) setRunning() *taskState {
	s.packetPending = false
	s.taskWaiting = false
	s.taskHolding = false
	return s
}

func (s *taskState) setWaiting() *taskState {
	s.packetPending = false
	s.taskHolding = false
	s.taskWaiting = true
	return s
}

func (s *taskState) setWaitingWithPacket() *taskState {
	s.taskHolding = false
	s.taskWaiting = true
	s.packetPending = true
	return s
}

func (s *taskState) isTaskHoldingOrWaiting() bool {
	return s.taskHolding || (!s.packetPending && s.taskWaiting)
}

func (s *taskState) isWaitingWithPacket() bool {
	return s.packetPending && s.taskWaiting && !s.taskHolding
}

func stateRunning() taskState {
	var s taskState
	s.setRunning()
	return s
}

func stateWaiting() taskState {
	var s taskState
	s.setWaiting()
	return s
}

func stateWaitingWithPacket() taskState {
	var s taskState
	s.setWaitingWithPacket()
	return s
}

type processFn func(work *packet, rec taskDataRecord) *taskControlBlock

type taskControlBlock struct {
	taskState
	input    *packet
	handle   taskDataRecord
	link     *taskControlBlock
	identity int32
	priority int32
	function processFn
}

func (t *taskControlBlock) addInputAndCheckPriority(p *packet, oldTask *taskControlBlock) *taskControlBlock {
	if t.input == nil {
		t.input = p
		t.packetPending = true
		if t.priority > oldTask.priority {
			return t
		}
	} else {
		t.input = appendPacket(p, t.input)
	}
	return oldTask
}

func (t *taskControlBlock) runTask() *taskControlBlock {
	var message *packet
	if t.isWaitingWithPacket() {
		message = t.input
		t.input = message.link
		if t.input == nil {
			t.setRunning()
		} else {
			t.setPacketPending()
		}
	}
	return t.function(message, t.handle)
}

type scheduler struct {
	taskList            *taskControlBlock
	currentTask         *taskControlBlock
	currentTaskIdentity int32
	taskTable           [numTypes]*taskControlBlock
	queueCount          int32
	holdCount           int32
}

func (s *scheduler) createPacket(link *packet, id, kind int32) *packet {
	return &packet{link: link, identity: id, kind: kind}
}

func (s *scheduler) createTask(id, prio int32, work *packet, state taskState, data taskDataRecord, fn processFn) {
	t := &taskControlBlock{
		taskState: state,
		input:     work,
		handle:    data,
		link:      s.taskList,
		identity:  id,
		priority:  prio,
		function:  fn,
	}
	s.taskList = t
	s.taskTable[id] = t
}

func (s *scheduler) createDevice(id, prio int32, work *packet, st taskState) {
	data := &deviceTaskDataRecord{}
	s.createTask(id, prio, work, st, data, func(workArg *packet, rec taskDataRecord) *taskControlBlock {
		d := rec.(*deviceTaskDataRecord)
		if workArg == nil {
			workArg = d.pending
			if workArg == nil {
				return s.markWaiting()
			}
			d.pending = nil
			return s.queuePacket(workArg)
		}
		d.pending = workArg
		return s.holdSelf()
	})
}

func (s *scheduler) createHandler(id, prio int32, work *packet, st taskState) {
	data := &handlerTaskDataRecord{}
	s.createTask(id, prio, work, st, data, func(workArg *packet, rec taskDataRecord) *taskControlBlock {
		h := rec.(*handlerTaskDataRecord)
		if workArg != nil {
			if workArg.kind == workPacketKind {
				h.workInAdd(workArg)
			} else {
				h.deviceInAdd(workArg)
			}
		}
		workPacket := h.workIn
		if workPacket == nil {
			return s.markWaiting()
		}
		count := workPacket.datum
		if count >= dataSize {
			h.workIn = workPacket.link
			return s.queuePacket(workPacket)
		}
		devicePacket := h.deviceIn
		if devicePacket == nil {
			return s.markWaiting()
		}
		h.deviceIn = devicePacket.link
		devicePacket.datum = workPacket.data[count]
		workPacket.datum = count + 1
		return s.queuePacket(devicePacket)
	})
}

func (s *scheduler) createIdler(id, prio int32, work *packet, st taskState) {
	data := &idleTaskDataRecord{control: 1, count: 10000}
	s.createTask(id, prio, work, st, data, func(_ *packet, rec taskDataRecord) *taskControlBlock {
		idle := rec.(*idleTaskDataRecord)
		idle.count--
		if idle.count == 0 {
			return s.holdSelf()
		}
		if (idle.control & 1) == 0 {
			idle.control /= 2
			return s.release(idDeviceA)
		}
		idle.control = (idle.control / 2) ^ 53256
		return s.release(idDeviceB)
	})
}

func (s *scheduler) createWorker(id, prio int32, work *packet, st taskState) {
	data := &workerTaskDataRecord{destination: idHandlerA, count: 0}
	s.createTask(id, prio, work, st, data, func(workArg *packet, rec taskDataRecord) *taskControlBlock {
		if workArg == nil {
			return s.markWaiting()
		}
		w := rec.(*workerTaskDataRecord)
		if w.destination == idHandlerA {
			w.destination = idHandlerB
		} else {
			w.destination = idHandlerA
		}
		workArg.identity = w.destination
		workArg.datum = 0
		for i := int32(0); i < dataSize; i++ {
			w.count++
			if w.count > 26 {
				w.count = 1
			}
			workArg.data[i] = 65 + w.count - 1
		}
		return s.queuePacket(workArg)
	})
}

func (s *scheduler) findTask(id int32) *taskControlBlock {
	t := s.taskTable[id]
	if t == nil {
		panic("findTask failed")
	}
	return t
}

func (s *scheduler) holdSelf() *taskControlBlock {
	s.holdCount++
	s.currentTask.taskHolding = true
	return s.currentTask.link
}

func (s *scheduler) queuePacket(p *packet) *taskControlBlock {
	task := s.findTask(p.identity)
	s.queueCount++
	p.link = nil
	p.identity = s.currentTaskIdentity
	return task.addInputAndCheckPriority(p, s.currentTask)
}

func (s *scheduler) release(id int32) *taskControlBlock {
	task := s.findTask(id)
	task.taskHolding = false
	if task.priority > s.currentTask.priority {
		return task
	}
	return s.currentTask
}

func (s *scheduler) markWaiting() *taskControlBlock {
	s.currentTask.taskWaiting = true
	return s.currentTask
}

func (s *scheduler) schedule() {
	s.currentTask = s.taskList
	for s.currentTask != nil {
		if s.currentTask.isTaskHoldingOrWaiting() {
			s.currentTask = s.currentTask.link
		} else {
			s.currentTaskIdentity = s.currentTask.identity
			s.currentTask = s.currentTask.runTask()
		}
	}
}

func (s *scheduler) start() bool {
	s.createIdler(idIdler, 0, nil, stateRunning())
	wkq := s.createPacket(nil, idWorker, workPacketKind)
	wkq = s.createPacket(wkq, idWorker, workPacketKind)
	s.createWorker(idWorker, 1000, wkq, stateWaitingWithPacket())

	wkq = s.createPacket(nil, idDeviceA, devicePacketKind)
	wkq = s.createPacket(wkq, idDeviceA, devicePacketKind)
	wkq = s.createPacket(wkq, idDeviceA, devicePacketKind)
	s.createHandler(idHandlerA, 2000, wkq, stateWaitingWithPacket())

	wkq = s.createPacket(nil, idDeviceB, devicePacketKind)
	wkq = s.createPacket(wkq, idDeviceB, devicePacketKind)
	wkq = s.createPacket(wkq, idDeviceB, devicePacketKind)
	s.createHandler(idHandlerB, 3000, wkq, stateWaitingWithPacket())

	s.createDevice(idDeviceA, 4000, nil, stateWaiting())
	s.createDevice(idDeviceB, 5000, nil, stateWaiting())

	s.schedule()
	return s.queueCount == 23246 && s.holdCount == 9297
}

type richardsBench struct{}

func (r *richardsBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		var s scheduler
		if !s.start() {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Richards", &richardsBench{}, os.Args, 9, 1, 20, 1))
}
