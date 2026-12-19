mod harness;

use harness::Benchmark;
use std::process::ExitCode;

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

const NONE: usize = usize::MAX;

struct Packet {
    link: usize,
    identity: i32,
    kind: i32,
    datum: i32,
    data: [i32; DATA_SIZE],
}

enum TaskDataRecord {
    Device { pending: usize },
    Handler { work_in: usize, device_in: usize },
    Idle { control: i32, count: i32 },
    Worker { destination: i32, count: i32 },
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

type ProcessFn = Box<dyn Fn(usize, usize, &mut Scheduler) -> usize>;

struct TaskControlBlock {
    link: usize,
    identity: i32,
    priority: i32,
    input: usize,
    handle: usize,
    state: TaskState,
    function: Option<ProcessFn>,
}

struct Scheduler {
    task_list: usize,
    current_task: usize,
    current_task_identity: i32,
    task_table: [usize; NUM_TYPES],
    queue_count: i32,
    hold_count: i32,
    packets: Vec<Packet>,
    task_data: Vec<TaskDataRecord>,
    tasks: Vec<TaskControlBlock>,
}

impl Scheduler {
    fn new() -> Self {
        Self {
            task_list: NONE,
            current_task: NONE,
            current_task_identity: 0,
            task_table: [NONE; NUM_TYPES],
            queue_count: 0,
            hold_count: 0,
            packets: Vec::new(),
            task_data: Vec::new(),
            tasks: Vec::new(),
        }
    }

    fn append_packet(&mut self, packet: usize, queue_head: usize) -> usize {
        self.packets[packet].link = NONE;
        if queue_head == NONE {
            return packet;
        }
        let mut mouse = queue_head;
        while self.packets[mouse].link != NONE {
            mouse = self.packets[mouse].link;
        }
        self.packets[mouse].link = packet;
        queue_head
    }

    fn create_packet(&mut self, link: usize, id: i32, kind: i32) -> usize {
        let idx = self.packets.len();
        self.packets.push(Packet {
            link,
            identity: id,
            kind,
            datum: 0,
            data: [0; DATA_SIZE],
        });
        idx
    }

    fn create_task(
        &mut self,
        id: i32,
        priority: i32,
        work: usize,
        state: TaskState,
        data: usize,
        function: ProcessFn,
    ) {
        let idx = self.tasks.len();
        self.tasks.push(TaskControlBlock {
            link: self.task_list,
            identity: id,
            priority,
            input: work,
            handle: data,
            state,
            function: Some(function),
        });
        self.task_list = idx;
        self.task_table[id as usize] = idx;
    }

    fn create_device(&mut self, id: i32, prio: i32, work: usize, st: TaskState) {
        let data = self.task_data.len();
        self.task_data.push(TaskDataRecord::Device { pending: NONE });
        self.create_task(
            id,
            prio,
            work,
            st,
            data,
            Box::new(|work_arg, rec, sched| {
                if work_arg == NONE {
                    let pending = match &mut sched.task_data[rec] {
                        TaskDataRecord::Device { pending } => {
                            let p = *pending;
                            if p != NONE {
                                *pending = NONE;
                            }
                            p
                        }
                        _ => unreachable!(),
                    };
                    if pending == NONE {
                        return sched.mark_waiting();
                    }
                    return sched.queue_packet(pending);
                }
                if let TaskDataRecord::Device { pending } = &mut sched.task_data[rec] {
                    *pending = work_arg;
                }
                sched.hold_self()
            }),
        );
    }

    fn create_handler(&mut self, id: i32, prio: i32, work: usize, st: TaskState) {
        let data = self.task_data.len();
        self.task_data.push(TaskDataRecord::Handler {
            work_in: NONE,
            device_in: NONE,
        });
        self.create_task(
            id,
            prio,
            work,
            st,
            data,
            Box::new(|work_arg, rec, sched| {
                if work_arg != NONE {
                    if sched.packets[work_arg].kind == WORK_PACKET_KIND {
                        let head = match &sched.task_data[rec] {
                            TaskDataRecord::Handler { work_in, .. } => *work_in,
                            _ => unreachable!(),
                        };
                        let new_head = sched.append_packet(work_arg, head);
                        if let TaskDataRecord::Handler { work_in, .. } = &mut sched.task_data[rec] {
                            *work_in = new_head;
                        }
                    } else {
                        let head = match &sched.task_data[rec] {
                            TaskDataRecord::Handler { device_in, .. } => *device_in,
                            _ => unreachable!(),
                        };
                        let new_head = sched.append_packet(work_arg, head);
                        if let TaskDataRecord::Handler { device_in, .. } =
                            &mut sched.task_data[rec]
                        {
                            *device_in = new_head;
                        }
                    }
                }
                let work_packet = match &sched.task_data[rec] {
                    TaskDataRecord::Handler { work_in, .. } => *work_in,
                    _ => unreachable!(),
                };
                if work_packet == NONE {
                    return sched.mark_waiting();
                }
                let count = sched.packets[work_packet].datum;
                if count >= DATA_SIZE as i32 {
                    let next = sched.packets[work_packet].link;
                    if let TaskDataRecord::Handler { work_in, .. } = &mut sched.task_data[rec] {
                        *work_in = next;
                    }
                    return sched.queue_packet(work_packet);
                }
                let device_packet = match &sched.task_data[rec] {
                    TaskDataRecord::Handler { device_in, .. } => *device_in,
                    _ => unreachable!(),
                };
                if device_packet == NONE {
                    return sched.mark_waiting();
                }
                let next_dev = sched.packets[device_packet].link;
                if let TaskDataRecord::Handler { device_in, .. } = &mut sched.task_data[rec] {
                    *device_in = next_dev;
                }
                let val = sched.packets[work_packet].data[count as usize];
                sched.packets[device_packet].datum = val;
                sched.packets[work_packet].datum = count + 1;
                sched.queue_packet(device_packet)
            }),
        );
    }

    fn create_idler(&mut self, id: i32, prio: i32, work: usize, st: TaskState) {
        let data = self.task_data.len();
        self.task_data.push(TaskDataRecord::Idle {
            control: 1,
            count: 10000,
        });
        self.create_task(
            id,
            prio,
            work,
            st,
            data,
            Box::new(|_, rec, sched| {
                let target = match &mut sched.task_data[rec] {
                    TaskDataRecord::Idle { control, count } => {
                        *count -= 1;
                        if *count == 0 {
                            NONE
                        } else if (*control & 1) == 0 {
                            *control /= 2;
                            DEVICE_A as usize
                        } else {
                            *control = (*control / 2) ^ 53256;
                            DEVICE_B as usize
                        }
                    }
                    _ => unreachable!(),
                };
                if target == NONE {
                    sched.hold_self()
                } else {
                    sched.release(target as i32)
                }
            }),
        );
    }

    fn create_worker(&mut self, id: i32, prio: i32, work: usize, st: TaskState) {
        let data = self.task_data.len();
        self.task_data.push(TaskDataRecord::Worker {
            destination: HANDLER_A,
            count: 0,
        });
        self.create_task(
            id,
            prio,
            work,
            st,
            data,
            Box::new(|work_arg, rec, sched| {
                if work_arg == NONE {
                    return sched.mark_waiting();
                }
                let (dest, bytes) = match &mut sched.task_data[rec] {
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
                sched.packets[work_arg].identity = dest;
                sched.packets[work_arg].datum = 0;
                sched.packets[work_arg].data = bytes;
                sched.queue_packet(work_arg)
            }),
        );
    }

    fn find_task(&self, id: i32) -> usize {
        let t = self.task_table[id as usize];
        if t == NONE {
            panic!("find_task failed");
        }
        t
    }

    fn hold_self(&mut self) -> usize {
        self.hold_count += 1;
        let cur = self.current_task;
        self.tasks[cur].state.task_holding = true;
        self.tasks[cur].link
    }

    fn queue_packet(&mut self, packet: usize) -> usize {
        let task = self.find_task(self.packets[packet].identity);
        self.queue_count += 1;
        self.packets[packet].link = NONE;
        self.packets[packet].identity = self.current_task_identity;
        let cur = self.current_task;
        let input = self.tasks[task].input;
        if input == NONE {
            self.tasks[task].input = packet;
            self.tasks[task].state.packet_pending = true;
            if self.tasks[task].priority > self.tasks[cur].priority {
                task
            } else {
                cur
            }
        } else {
            let new_head = self.append_packet(packet, input);
            self.tasks[task].input = new_head;
            cur
        }
    }

    fn release(&mut self, id: i32) -> usize {
        let task = self.find_task(id);
        self.tasks[task].state.task_holding = false;
        let cur = self.current_task;
        if self.tasks[task].priority > self.tasks[cur].priority {
            task
        } else {
            cur
        }
    }

    fn mark_waiting(&mut self) -> usize {
        let cur = self.current_task;
        self.tasks[cur].state.task_waiting = true;
        cur
    }

    fn schedule(&mut self) {
        self.current_task = self.task_list;
        while self.current_task != NONE {
            let cur = self.current_task;
            if self.tasks[cur].state.is_task_holding_or_waiting() {
                self.current_task = self.tasks[cur].link;
            } else {
                self.current_task_identity = self.tasks[cur].identity;
                let mut message = NONE;
                if self.tasks[cur].state.is_waiting_with_packet() {
                    message = self.tasks[cur].input;
                    let next_msg = self.packets[message].link;
                    self.tasks[cur].input = next_msg;
                    if next_msg == NONE {
                        self.tasks[cur].state.set_running();
                    } else {
                        self.tasks[cur].state.set_packet_pending();
                    }
                }
                let handle = self.tasks[cur].handle;
                let func = self.tasks[cur].function.take().expect("task function");
                let next_task = func(message, handle, self);
                self.tasks[cur].function = Some(func);
                self.current_task = next_task;
            }
        }
    }

    fn start(&mut self) -> bool {
        self.create_idler(IDLER, 0, NONE, TaskState::running());
        let mut wkq = self.create_packet(NONE, WORKER, WORK_PACKET_KIND);
        wkq = self.create_packet(wkq, WORKER, WORK_PACKET_KIND);
        self.create_worker(WORKER, 1000, wkq, TaskState::waiting_with_packet());

        wkq = self.create_packet(NONE, DEVICE_A, DEVICE_PACKET_KIND);
        wkq = self.create_packet(wkq, DEVICE_A, DEVICE_PACKET_KIND);
        wkq = self.create_packet(wkq, DEVICE_A, DEVICE_PACKET_KIND);
        self.create_handler(HANDLER_A, 2000, wkq, TaskState::waiting_with_packet());

        wkq = self.create_packet(NONE, DEVICE_B, DEVICE_PACKET_KIND);
        wkq = self.create_packet(wkq, DEVICE_B, DEVICE_PACKET_KIND);
        wkq = self.create_packet(wkq, DEVICE_B, DEVICE_PACKET_KIND);
        self.create_handler(HANDLER_B, 3000, wkq, TaskState::waiting_with_packet());

        self.create_device(DEVICE_A, 4000, NONE, TaskState::waiting());
        self.create_device(DEVICE_B, 5000, NONE, TaskState::waiting());

        self.schedule();
        self.queue_count == 23246 && self.hold_count == 9297
    }
}

struct Richards;

impl Benchmark for Richards {
    type Output = bool;

    fn benchmark(&mut self) -> bool {
        Scheduler::new().start()
    }

    fn verify_result(&self, result: bool) -> bool {
        result
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Richards", Richards, 9, 1, 20, 1)
}
