using System;

namespace Awfy.Benchmarks
{
    public sealed class Richards : IBenchmark
    {
        private const int IdIdler = 0;
        private const int IdWorker = 1;
        private const int IdHandlerA = 2;
        private const int IdHandlerB = 3;
        private const int IdDeviceA = 4;
        private const int IdDeviceB = 5;
        private const int NumTypes = 6;

        private const int DevicePacketKind = 0;
        private const int WorkPacketKind = 1;
        private const int DataSize = 4;

        private sealed class Packet
        {
            public Packet Link;
            public int Identity;
            public readonly int Kind;
            public int Datum;
            public readonly int[] Data = new int[DataSize];

            public Packet(Packet link, int id, int kind)
            {
                Link = link;
                Identity = id;
                Kind = kind;
            }
        }

        private static Packet AppendPacket(Packet packet, Packet queueHead)
        {
            packet.Link = null;
            if (queueHead == null)
            {
                return packet;
            }
            Packet mouse = queueHead;
            while (mouse.Link != null)
            {
                mouse = mouse.Link;
            }
            mouse.Link = packet;
            return queueHead;
        }

        private abstract class TaskDataRecord
        {
        }

        private sealed class DeviceTaskDataRecord : TaskDataRecord
        {
            public Packet Pending;
        }

        private sealed class HandlerTaskDataRecord : TaskDataRecord
        {
            public Packet WorkIn;
            public Packet DeviceIn;

            public void WorkInAdd(Packet packet) => WorkIn = AppendPacket(packet, WorkIn);
            public void DeviceInAdd(Packet packet) => DeviceIn = AppendPacket(packet, DeviceIn);
        }

        private sealed class IdleTaskDataRecord : TaskDataRecord
        {
            public int Control = 1;
            public int Count = 10000;
        }

        private sealed class WorkerTaskDataRecord : TaskDataRecord
        {
            public int Destination = IdHandlerA;
            public int Count;
        }

        private class TaskState
        {
            protected bool TaskHolding;
            protected bool TaskWaiting;
            protected bool PacketPending;

            public bool IsPacketPending() => PacketPending;
            public bool IsTaskWaiting() => TaskWaiting;
            public bool IsTaskHolding() => TaskHolding;
            public void SetTaskHolding(bool v) => TaskHolding = v;
            public void SetTaskWaiting(bool v) => TaskWaiting = v;

            public TaskState SetPacketPending()
            {
                PacketPending = true;
                TaskWaiting = false;
                TaskHolding = false;
                return this;
            }

            public TaskState SetRunning()
            {
                PacketPending = false;
                TaskWaiting = false;
                TaskHolding = false;
                return this;
            }

            public TaskState SetWaiting()
            {
                PacketPending = false;
                TaskHolding = false;
                TaskWaiting = true;
                return this;
            }

            public TaskState SetWaitingWithPacket()
            {
                TaskHolding = false;
                TaskWaiting = true;
                PacketPending = true;
                return this;
            }

            public bool IsTaskHoldingOrWaiting() => TaskHolding || (!PacketPending && TaskWaiting);
            public bool IsWaitingWithPacket() => PacketPending && TaskWaiting && !TaskHolding;

            public static TaskState WithRunning()
            {
                TaskState s = new TaskState();
                s.SetRunning();
                return s;
            }

            public static TaskState WithWaiting()
            {
                TaskState s = new TaskState();
                s.SetWaiting();
                return s;
            }

            public static TaskState WithWaitingWithPacket()
            {
                TaskState s = new TaskState();
                s.SetWaitingWithPacket();
                return s;
            }
        }

        private sealed class TaskControlBlock : TaskState
        {
            private Packet _input;
            private readonly TaskDataRecord _handle;

            public readonly TaskControlBlock Link;
            public readonly int Identity;
            public readonly int Priority;
            public readonly Func<Packet, TaskDataRecord, TaskControlBlock> Function;

            public TaskControlBlock(
                TaskControlBlock link,
                int id,
                int prio,
                Packet initWork,
                TaskState initState,
                TaskDataRecord privateData,
                Func<Packet, TaskDataRecord, TaskControlBlock> fn)
            {
                Link = link;
                Identity = id;
                Priority = prio;
                _input = initWork;
                _handle = privateData;
                Function = fn;
                PacketPending = initState.IsPacketPending();
                TaskWaiting = initState.IsTaskWaiting();
                TaskHolding = initState.IsTaskHolding();
            }

            public TaskControlBlock AddInputAndCheckPriority(Packet packet, TaskControlBlock oldTask)
            {
                if (_input == null)
                {
                    _input = packet;
                    PacketPending = true;
                    if (Priority > oldTask.Priority)
                    {
                        return this;
                    }
                }
                else
                {
                    _input = AppendPacket(packet, _input);
                }
                return oldTask;
            }

            public TaskControlBlock RunTask()
            {
                Packet message = null;
                if (IsWaitingWithPacket())
                {
                    message = _input;
                    _input = message.Link;
                    if (_input == null)
                    {
                        SetRunning();
                    }
                    else
                    {
                        SetPacketPending();
                    }
                }
                return Function(message, _handle);
            }
        }

        private sealed class Scheduler
        {
            private TaskControlBlock _taskList;
            private TaskControlBlock _currentTask;
            private int _currentTaskIdentity;
            private readonly TaskControlBlock[] _taskTable = new TaskControlBlock[NumTypes];
            private int _queueCount;
            private int _holdCount;

            private Packet CreatePacket(Packet link, int id, int kind) => new Packet(link, id, kind);

            private void CreateTask(
                int id,
                int prio,
                Packet work,
                TaskState state,
                TaskDataRecord data,
                Func<Packet, TaskDataRecord, TaskControlBlock> fn)
            {
                TaskControlBlock t = new TaskControlBlock(_taskList, id, prio, work, state, data, fn);
                _taskList = t;
                _taskTable[id] = t;
            }

            private void CreateDevice(int id, int prio, Packet work, TaskState st)
            {
                DeviceTaskDataRecord data = new DeviceTaskDataRecord();
                CreateTask(id, prio, work, st, data, (workArg, rec) =>
                {
                    DeviceTaskDataRecord d = (DeviceTaskDataRecord)rec;
                    if (workArg == null)
                    {
                        workArg = d.Pending;
                        if (workArg == null)
                        {
                            return MarkWaiting();
                        }
                        d.Pending = null;
                        return QueuePacket(workArg);
                    }
                    d.Pending = workArg;
                    return HoldSelf();
                });
            }

            private void CreateHandler(int id, int prio, Packet work, TaskState st)
            {
                HandlerTaskDataRecord data = new HandlerTaskDataRecord();
                CreateTask(id, prio, work, st, data, (workArg, rec) =>
                {
                    HandlerTaskDataRecord h = (HandlerTaskDataRecord)rec;
                    if (workArg != null)
                    {
                        if (workArg.Kind == WorkPacketKind)
                        {
                            h.WorkInAdd(workArg);
                        }
                        else
                        {
                            h.DeviceInAdd(workArg);
                        }
                    }
                    Packet workPacket = h.WorkIn;
                    if (workPacket == null)
                    {
                        return MarkWaiting();
                    }
                    int count = workPacket.Datum;
                    if (count >= DataSize)
                    {
                        h.WorkIn = workPacket.Link;
                        return QueuePacket(workPacket);
                    }
                    Packet devicePacket = h.DeviceIn;
                    if (devicePacket == null)
                    {
                        return MarkWaiting();
                    }
                    h.DeviceIn = devicePacket.Link;
                    devicePacket.Datum = workPacket.Data[count];
                    workPacket.Datum = count + 1;
                    return QueuePacket(devicePacket);
                });
            }

            private void CreateIdler(int id, int prio, Packet work, TaskState st)
            {
                IdleTaskDataRecord data = new IdleTaskDataRecord();
                CreateTask(id, prio, work, st, data, (_, rec) =>
                {
                    IdleTaskDataRecord idle = (IdleTaskDataRecord)rec;
                    idle.Count--;
                    if (idle.Count == 0)
                    {
                        return HoldSelf();
                    }
                    if ((idle.Control & 1) == 0)
                    {
                        idle.Control /= 2;
                        return Release(IdDeviceA);
                    }
                    idle.Control = (idle.Control / 2) ^ 53256;
                    return Release(IdDeviceB);
                });
            }

            private void CreateWorker(int id, int prio, Packet work, TaskState st)
            {
                WorkerTaskDataRecord data = new WorkerTaskDataRecord();
                CreateTask(id, prio, work, st, data, (workArg, rec) =>
                {
                    if (workArg == null)
                    {
                        return MarkWaiting();
                    }
                    WorkerTaskDataRecord w = (WorkerTaskDataRecord)rec;
                    w.Destination = (w.Destination == IdHandlerA) ? IdHandlerB : IdHandlerA;
                    workArg.Identity = w.Destination;
                    workArg.Datum = 0;
                    for (int i = 0; i < DataSize; i++)
                    {
                        w.Count++;
                        if (w.Count > 26)
                        {
                            w.Count = 1;
                        }
                        workArg.Data[i] = 65 + w.Count - 1;
                    }
                    return QueuePacket(workArg);
                });
            }

            private TaskControlBlock FindTask(int id)
            {
                TaskControlBlock t = _taskTable[id];
                if (t == null)
                {
                    throw new InvalidOperationException("find_task failed");
                }
                return t;
            }

            private TaskControlBlock HoldSelf()
            {
                _holdCount++;
                _currentTask.SetTaskHolding(true);
                return _currentTask.Link;
            }

            private TaskControlBlock QueuePacket(Packet packet)
            {
                TaskControlBlock task = FindTask(packet.Identity);
                _queueCount++;
                packet.Link = null;
                packet.Identity = _currentTaskIdentity;
                return task.AddInputAndCheckPriority(packet, _currentTask);
            }

            private TaskControlBlock Release(int id)
            {
                TaskControlBlock task = FindTask(id);
                task.SetTaskHolding(false);
                return (task.Priority > _currentTask.Priority) ? task : _currentTask;
            }

            private TaskControlBlock MarkWaiting()
            {
                _currentTask.SetTaskWaiting(true);
                return _currentTask;
            }

            private void Schedule()
            {
                _currentTask = _taskList;
                while (_currentTask != null)
                {
                    if (_currentTask.IsTaskHoldingOrWaiting())
                    {
                        _currentTask = _currentTask.Link;
                    }
                    else
                    {
                        _currentTaskIdentity = _currentTask.Identity;
                        _currentTask = _currentTask.RunTask();
                    }
                }
            }

            public bool Start()
            {
                CreateIdler(IdIdler, 0, null, TaskState.WithRunning());
                Packet wkq = CreatePacket(null, IdWorker, WorkPacketKind);
                wkq = CreatePacket(wkq, IdWorker, WorkPacketKind);
                CreateWorker(IdWorker, 1000, wkq, TaskState.WithWaitingWithPacket());

                wkq = CreatePacket(null, IdDeviceA, DevicePacketKind);
                wkq = CreatePacket(wkq, IdDeviceA, DevicePacketKind);
                wkq = CreatePacket(wkq, IdDeviceA, DevicePacketKind);
                CreateHandler(IdHandlerA, 2000, wkq, TaskState.WithWaitingWithPacket());

                wkq = CreatePacket(null, IdDeviceB, DevicePacketKind);
                wkq = CreatePacket(wkq, IdDeviceB, DevicePacketKind);
                wkq = CreatePacket(wkq, IdDeviceB, DevicePacketKind);
                CreateHandler(IdHandlerB, 3000, wkq, TaskState.WithWaitingWithPacket());

                CreateDevice(IdDeviceA, 4000, null, TaskState.WithWaiting());
                CreateDevice(IdDeviceB, 5000, null, TaskState.WithWaiting());

                Schedule();
                return _queueCount == 23246 && _holdCount == 9297;
            }
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (!new Scheduler().Start())
                {
                    return false;
                }
            }
            return true;
        }
    }
}
