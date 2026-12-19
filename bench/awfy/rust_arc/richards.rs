mod harness;

use harness::Benchmark;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::{Rc, Weak};

const IDLER: i32 = 0;
const WORKER: i32 = 1;
const HANDLER_A: i32 = 2;
const HANDLER_B: i32 = 3;
const DEVICE_A: i32 = 4;
const DEVICE_B: i32 = 5;
const NUM_TYPES: usize = 6;

const DEVICE_PACKET_KIND: i32 = 0;
const WORK_PACKET_KIND: i32 = 1;
const DATA_SIZE: usize = 4;

type PacketRef = Rc<RefCell<Packet>>;
type DataRef = Rc<RefCell<TaskDataRecord>>;
type TcbRef = Rc<RefCell<TaskControlBlock>>;
type TcbWeak = Weak<RefCell<TaskControlBlock>>;
type SchedRef = Rc<RefCell<Scheduler>>;
type ProcessFn = Rc<dyn Fn(Option<PacketRef>, DataRef) -> Option<TcbRef>>;

struct Packet {
    link: Option<PacketRef>,
    identity: i32,
    kind: i32,
    datum: i32,
    data: [i32; DATA_SIZE],
}

impl Packet {
    fn new(link: Option<PacketRef>, identity: i32, kind: i32) -> PacketRef {
        Rc::new(RefCell::new(Self {
            link,
            identity,
            kind,
            datum: 0,
            data: [0; DATA_SIZE],
        }))
    }
}

fn append_packet(packet: PacketRef, queue_head: Option<PacketRef>) -> PacketRef {
    packet.borrow_mut().link = None;
    let Some(head) = queue_head else {
        return packet;
    };
    let mut mouse = head.clone();
    loop {
        let next = mouse.borrow().link.clone();
        match next {
            Some(n) => mouse = n,
            None => {
                mouse.borrow_mut().link = Some(packet);
                return head;
            }
        }
    }
}

enum TaskDataRecord {
    Device {
        pending: Option<PacketRef>,
    },
    Handler {
        work_in: Option<PacketRef>,
        device_in: Option<PacketRef>,
    },
    Idle {
        control: i32,
        count: i32,
    },
    Worker {
        destination: i32,
        count: i32,
    },
}

#[derive(Clone, Copy)]
struct TaskState {
    task_holding: bool,
    task_waiting: bool,
    packet_pending: bool,
}

impl TaskState {
    fn running() -> Self {
        Self {
            packet_pending: false,
            task_waiting: false,
            task_holding: false,
        }
    }

    fn waiting() -> Self {
        Self {
            packet_pending: false,
            task_waiting: true,
            task_holding: false,
        }
    }

    fn waiting_with_packet() -> Self {
        Self {
            packet_pending: true,
            task_waiting: true,
            task_holding: false,
        }
    }

    fn set_running(&mut self) {
        self.packet_pending = false;
        self.task_waiting = false;
        self.task_holding = false;
    }

    fn set_packet_pending(&mut self) {
        self.packet_pending = true;
        self.task_waiting = false;
        self.task_holding = false;
    }

    fn is_task_holding_or_waiting(&self) -> bool {
        self.task_holding || (!self.packet_pending && self.task_waiting)
    }

    fn is_waiting_with_packet(&self) -> bool {
        self.packet_pending && self.task_waiting && !self.task_holding
    }
}

struct TaskControlBlock {
    link: Option<TcbRef>,
    identity: i32,
    priority: i32,
    input: Option<PacketRef>,
    handle: DataRef,
    state: TaskState,
    function: ProcessFn,
}

impl TaskControlBlock {
    fn add_input_and_check_priority(task: &TcbRef, packet: PacketRef, old_task: &TcbRef) -> TcbRef {
        let old_prio = old_task.borrow().priority;
        let (should_switch, current_input) = {
            let mut tb = task.borrow_mut();
            if tb.input.is_none() {
                tb.input = Some(packet);
                tb.state.packet_pending = true;
                return if tb.priority > old_prio {
                    task.clone()
                } else {
                    old_task.clone()
                };
            }
            (false, tb.input.clone())
        };
        let _ = should_switch;
        let new_head = append_packet(packet, current_input);
        task.borrow_mut().input = Some(new_head);
        old_task.clone()
    }

    fn run_task(task: &TcbRef) -> Option<TcbRef> {
        let (message, handle, func) = {
            let mut tb = task.borrow_mut();
            let mut message = None;
            if tb.state.is_waiting_with_packet() {
                let msg = tb.input.take().expect("waiting_with_packet input");
                let next_msg = msg.borrow().link.clone();
                tb.input = next_msg.clone();
                if next_msg.is_none() {
                    tb.state.set_running();
                } else {
                    tb.state.set_packet_pending();
                }
                message = Some(msg);
            }
            (message, tb.handle.clone(), tb.function.clone())
        };
        func(message, handle)
    }
}

struct Scheduler {
    task_list: Option<TcbRef>,
    current_task: Option<TcbWeak>,
    current_task_identity: i32,
    task_table: [Option<TcbRef>; NUM_TYPES],
    queue_count: i32,
    hold_count: i32,
}

impl Scheduler {
    fn new() -> SchedRef {
        Rc::new(RefCell::new(Self {
            task_list: None,
            current_task: None,
            current_task_identity: 0,
            task_table: [None, None, None, None, None, None],
            queue_count: 0,
            hold_count: 0,
        }))
    }

    fn create_task(
        &mut self,
        id: i32,
        prio: i32,
        work: Option<PacketRef>,
        state: TaskState,
        handle: DataRef,
        function: ProcessFn,
    ) {
        let t = Rc::new(RefCell::new(TaskControlBlock {
            link: self.task_list.clone(),
            identity: id,
            priority: prio,
            input: work,
            handle,
            state,
            function,
        }));
        self.task_list = Some(t.clone());
        self.task_table[id as usize] = Some(t);
    }

    fn create_device(sched: &SchedRef, id: i32, prio: i32, work: Option<PacketRef>, st: TaskState) {
        let data = Rc::new(RefCell::new(TaskDataRecord::Device { pending: None }));
        let weak_sched = Rc::downgrade(sched);
        let func: ProcessFn = Rc::new(move |work_arg, rec| {
            let s = weak_sched.upgrade().expect("scheduler alive");
            if work_arg.is_none() {
                let pending = match &mut *rec.borrow_mut() {
                    TaskDataRecord::Device { pending } => pending.take(),
                    _ => unreachable!(),
                };
                return match pending {
                    None => Scheduler::mark_waiting(&s),
                    Some(pkt) => Scheduler::queue_packet(&s, pkt),
                };
            }
            if let TaskDataRecord::Device { pending } = &mut *rec.borrow_mut() {
                *pending = work_arg;
            }
            Scheduler::hold_self(&s)
        });
        sched.borrow_mut().create_task(id, prio, work, st, data, func);
    }

    fn create_handler(
        sched: &SchedRef,
        id: i32,
        prio: i32,
        work: Option<PacketRef>,
        st: TaskState,
    ) {
        let data = Rc::new(RefCell::new(TaskDataRecord::Handler {
            work_in: None,
            device_in: None,
        }));
        let weak_sched = Rc::downgrade(sched);
        let func: ProcessFn = Rc::new(move |work_arg, rec| {
            let s = weak_sched.upgrade().expect("scheduler alive");
            if let Some(pkt) = work_arg {
                let is_work = pkt.borrow().kind == WORK_PACKET_KIND;
                let mut rb = rec.borrow_mut();
                if let TaskDataRecord::Handler { work_in, device_in } = &mut *rb {
                    if is_work {
                        let head = work_in.take();
                        *work_in = Some(append_packet(pkt, head));
                    } else {
                        let head = device_in.take();
                        *device_in = Some(append_packet(pkt, head));
                    }
                }
            }
            let work_packet = match &*rec.borrow() {
                TaskDataRecord::Handler { work_in, .. } => work_in.clone(),
                _ => unreachable!(),
            };
            let Some(wp) = work_packet else {
                return Scheduler::mark_waiting(&s);
            };
            let count = wp.borrow().datum;
            if count >= DATA_SIZE as i32 {
                let next = wp.borrow().link.clone();
                if let TaskDataRecord::Handler { work_in, .. } = &mut *rec.borrow_mut() {
                    *work_in = next;
                }
                return Scheduler::queue_packet(&s, wp);
            }
            let device_packet = match &*rec.borrow() {
                TaskDataRecord::Handler { device_in, .. } => device_in.clone(),
                _ => unreachable!(),
            };
            let Some(dp) = device_packet else {
                return Scheduler::mark_waiting(&s);
            };
            let next_dev = dp.borrow().link.clone();
            if let TaskDataRecord::Handler { device_in, .. } = &mut *rec.borrow_mut() {
                *device_in = next_dev;
            }
            let val = wp.borrow().data[count as usize];
            dp.borrow_mut().datum = val;
            wp.borrow_mut().datum = count + 1;
            Scheduler::queue_packet(&s, dp)
        });
        sched.borrow_mut().create_task(id, prio, work, st, data, func);
    }

    fn create_idler(sched: &SchedRef, id: i32, prio: i32, work: Option<PacketRef>, st: TaskState) {
        let data = Rc::new(RefCell::new(TaskDataRecord::Idle {
            control: 1,
            count: 10000,
        }));
        let weak_sched = Rc::downgrade(sched);
        let func: ProcessFn = Rc::new(move |_, rec| {
            let s = weak_sched.upgrade().expect("scheduler alive");
            let release_id = match &mut *rec.borrow_mut() {
                TaskDataRecord::Idle { control, count } => {
                    *count -= 1;
                    if *count == 0 {
                        None
                    } else if (*control & 1) == 0 {
                        *control /= 2;
                        Some(DEVICE_A)
                    } else {
                        *control = (*control / 2) ^ 53256;
                        Some(DEVICE_B)
                    }
                }
                _ => unreachable!(),
            };
            match release_id {
                None => Scheduler::hold_self(&s),
                Some(target) => Scheduler::release(&s, target),
            }
        });
        sched.borrow_mut().create_task(id, prio, work, st, data, func);
    }

    fn create_worker(sched: &SchedRef, id: i32, prio: i32, work: Option<PacketRef>, st: TaskState) {
        let data = Rc::new(RefCell::new(TaskDataRecord::Worker {
            destination: HANDLER_A,
            count: 0,
        }));
        let weak_sched = Rc::downgrade(sched);
        let func: ProcessFn = Rc::new(move |work_arg, rec| {
            let s = weak_sched.upgrade().expect("scheduler alive");
            let Some(wp) = work_arg else {
                return Scheduler::mark_waiting(&s);
            };
            let (dest, bytes) = match &mut *rec.borrow_mut() {
                TaskDataRecord::Worker { destination, count } => {
                    *destination = if *destination == HANDLER_A {
                        HANDLER_B
                    } else {
                        HANDLER_A
                    };
                    let mut bytes = [0i32; DATA_SIZE];
                    for slot in &mut bytes {
                        *count += 1;
                        if *count > 26 {
                            *count = 1;
                        }
                        *slot = 65 + *count - 1;
                    }
                    (*destination, bytes)
                }
                _ => unreachable!(),
            };
            {
                let mut wb = wp.borrow_mut();
                wb.identity = dest;
                wb.datum = 0;
                wb.data = bytes;
            }
            Scheduler::queue_packet(&s, wp)
        });
        sched.borrow_mut().create_task(id, prio, work, st, data, func);
    }

    fn find_task(&self, id: i32) -> TcbRef {
        self.task_table[id as usize]
            .clone()
            .expect("find_task failed")
    }

    fn hold_self(sched: &SchedRef) -> Option<TcbRef> {
        let cur = {
            let mut sb = sched.borrow_mut();
            sb.hold_count += 1;
            sb.current_task
                .as_ref()
                .and_then(Weak::upgrade)
                .expect("current_task")
        };
        let next = {
            let mut tb = cur.borrow_mut();
            tb.state.task_holding = true;
            tb.link.clone()
        };
        next
    }

    fn queue_packet(sched: &SchedRef, packet: PacketRef) -> Option<TcbRef> {
        let (task, cur, cur_id) = {
            let mut sb = sched.borrow_mut();
            let target_id = packet.borrow().identity;
            let task = sb.find_task(target_id);
            sb.queue_count += 1;
            let cur = sb
                .current_task
                .as_ref()
                .and_then(Weak::upgrade)
                .expect("current_task");
            (task, cur, sb.current_task_identity)
        };
        {
            let mut pb = packet.borrow_mut();
            pb.link = None;
            pb.identity = cur_id;
        }
        Some(TaskControlBlock::add_input_and_check_priority(&task, packet, &cur))
    }

    fn release(sched: &SchedRef, id: i32) -> Option<TcbRef> {
        let (task, cur) = {
            let sb = sched.borrow();
            let task = sb.find_task(id);
            let cur = sb
                .current_task
                .as_ref()
                .and_then(Weak::upgrade)
                .expect("current_task");
            (task, cur)
        };
        task.borrow_mut().state.task_holding = false;
        let t_prio = task.borrow().priority;
        let c_prio = cur.borrow().priority;
        if t_prio > c_prio {
            Some(task)
        } else {
            Some(cur)
        }
    }

    fn mark_waiting(sched: &SchedRef) -> Option<TcbRef> {
        let cur = sched
            .borrow()
            .current_task
            .as_ref()
            .and_then(Weak::upgrade)
            .expect("current_task");
        cur.borrow_mut().state.task_waiting = true;
        Some(cur)
    }

    fn schedule(sched: &SchedRef) {
        let first = sched.borrow().task_list.clone();
        sched.borrow_mut().current_task = first.as_ref().map(Rc::downgrade);
        loop {
            let cur_opt = sched
                .borrow()
                .current_task
                .as_ref()
                .and_then(Weak::upgrade);
            let Some(cur) = cur_opt else {
                break;
            };
            let (holding_or_waiting, link, id) = {
                let cb = cur.borrow();
                (
                    cb.state.is_task_holding_or_waiting(),
                    cb.link.clone(),
                    cb.identity,
                )
            };
            let next = if holding_or_waiting {
                link
            } else {
                sched.borrow_mut().current_task_identity = id;
                TaskControlBlock::run_task(&cur)
            };
            sched.borrow_mut().current_task = next.as_ref().map(Rc::downgrade);
        }
    }

    fn start() -> bool {
        let sched = Scheduler::new();
        Scheduler::create_idler(&sched, IDLER, 0, None, TaskState::running());

        let mut wkq = Packet::new(None, WORKER, WORK_PACKET_KIND);
        wkq = Packet::new(Some(wkq), WORKER, WORK_PACKET_KIND);
        Scheduler::create_worker(&sched, WORKER, 1000, Some(wkq), TaskState::waiting_with_packet());

        wkq = Packet::new(None, DEVICE_A, DEVICE_PACKET_KIND);
        wkq = Packet::new(Some(wkq), DEVICE_A, DEVICE_PACKET_KIND);
        wkq = Packet::new(Some(wkq), DEVICE_A, DEVICE_PACKET_KIND);
        Scheduler::create_handler(
            &sched,
            HANDLER_A,
            2000,
            Some(wkq),
            TaskState::waiting_with_packet(),
        );

        wkq = Packet::new(None, DEVICE_B, DEVICE_PACKET_KIND);
        wkq = Packet::new(Some(wkq), DEVICE_B, DEVICE_PACKET_KIND);
        wkq = Packet::new(Some(wkq), DEVICE_B, DEVICE_PACKET_KIND);
        Scheduler::create_handler(
            &sched,
            HANDLER_B,
            3000,
            Some(wkq),
            TaskState::waiting_with_packet(),
        );

        Scheduler::create_device(&sched, DEVICE_A, 4000, None, TaskState::waiting());
        Scheduler::create_device(&sched, DEVICE_B, 5000, None, TaskState::waiting());

        Scheduler::schedule(&sched);
        let sb = sched.borrow();
        sb.queue_count == 23246 && sb.hold_count == 9297
    }
}

struct Richards;

impl Benchmark for Richards {
    type Output = bool;

    fn benchmark(&mut self) -> bool {
        Scheduler::start()
    }

    fn verify_result(&self, result: bool) -> bool {
        result
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Richards", Richards, 9, 1, 20, 1)
}
