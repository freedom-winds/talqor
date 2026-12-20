# Linux Nim ORC CyclicMixedGraph benchmark (matches bench/scale/talqor/cyclic_mixed_graph.tq).
# Strong cyclic `ref object` pointers; NO `{.acyclic.}` pragma (CycleNode is genuinely cyclic).
# Explicit `GC_fullCollect()` endpoint matches Talqor's `gc_collect()`.
import harness

type
  CycleNode = ref object
    id: int64
    next: CycleNode
    peer: CycleNode

when defined(manualAcyclic):
  # ScratchNode is genuinely acyclic (separate type); optional manual annotation only.
  type
    ScratchNode {.acyclic.} = ref object
      val: int64
      left: ScratchNode
      right: ScratchNode
else:
  type
    ScratchNode = ref object
      val: int64
      left: ScratchNode
      right: ScratchNode

proc makeCycle3(baseId: int64): CycleNode =
  let a = CycleNode(id: baseId)
  let b = CycleNode(id: baseId + 1)
  let c = CycleNode(id: baseId + 2)
  a.next = b
  b.next = c
  c.next = a
  a.peer = c
  return a

proc spawnDeadCycles(count: int, seedBase: int64): int64 =
  var acc = 0'i64
  for i in 0 ..< count:
    let x = CycleNode(id: seedBase + i.int64 * 2)
    let y = CycleNode(id: seedBase + i.int64 * 2 + 1)
    x.next = y
    y.next = x
    acc += x.id + y.id
  return acc

proc buildScratch(lo: int64, hi: int64): ScratchNode =
  if lo > hi:
    return nil
  let mid = lo + (hi - lo) div 2
  let left = buildScratch(lo, mid - 1)
  let right = buildScratch(mid + 1, hi)
  return ScratchNode(val: mid, left: left, right: right)

proc sumScratch(root: ScratchNode): int64 =
  if root.isNil:
    return 0
  return root.val + sumScratch(root.left) + sumScratch(root.right)

proc verifyLiveClusters(roots: seq[CycleNode]): int64 =
  var total = 0'i64
  for i in 0 ..< roots.len:
    let a = roots[i]
    if a.isNil:
      quit("Unexpected nil root in CyclicMixedGraph", 1)
    let b = a.next
    if b.isNil:
      quit("Broken cycle edge a.next in CyclicMixedGraph", 1)
    let c = b.next
    if c.isNil:
      quit("Broken cycle edge b.next in CyclicMixedGraph", 1)
    let back = c.next
    if back.isNil or back.id != a.id:
      quit("Broken cycle closure c.next in CyclicMixedGraph", 1)
    total += a.id + b.id + c.id
  return total

proc runOnce(n: int, roundsIn: int): int64 =
  let rounds = if roundsIn < 1: 1 else: roundsIn
  let liveCount = max(1, n div 10)
  let deadPerRound = max(1, n div (5 * rounds))
  let scratchN = max(15, n div (5 * rounds)).int64
  let expectedScratch = (scratchN * (scratchN + 1)) div 2

  var roots = newSeq[CycleNode](liveCount)
  var expectedLive = 0'i64
  for i in 0 ..< liveCount:
    let baseId = i.int64 * 3 + 1
    roots[i] = makeCycle3(baseId)
    expectedLive += baseId + (baseId + 1) + (baseId + 2)

  for r in 0 ..< rounds:
    let deadSum = spawnDeadCycles(deadPerRound, r.int64 * 1000000 + 1)
    if deadSum <= 0:
      quit("Invalid deadSum in CyclicMixedGraph", 1)
    var st = buildScratch(1, scratchN)
    let ssum = sumScratch(st)
    if ssum != expectedScratch:
      quit("Scratch checksum mismatch in CyclicMixedGraph", 1)
    st = nil
    let gotLive = verifyLiveClusters(roots)
    if gotLive != expectedLive:
      quit("Live cluster checksum mismatch in CyclicMixedGraph", 1)

  for i in 0 ..< liveCount:
    roots[i] = nil
  roots = @[]
  GC_fullCollect()
  return expectedLive

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let n = argOrDefault(3, 50000)
  let rounds = max(1, argOrDefault(4, 5))
  let liveCount = max(1, n div 10)
  let deadPerRound = max(1, n div (5 * rounds))
  let scratchN = max(15, n div (5 * rounds)).int64
  let expectedScratch = (scratchN * (scratchN + 1)) div 2
  var lastChecksum = 0'i64

  for w in 0 ..< warmup:
    lastChecksum = runOnce(n, rounds)

  for s in 0 ..< samples:
    let t0 = nowNs()
    var roots = newSeq[CycleNode](liveCount)
    var expectedLive = 0'i64
    for i in 0 ..< liveCount:
      let baseId = i.int64 * 3 + 1
      roots[i] = makeCycle3(baseId)
      expectedLive += baseId + (baseId + 1) + (baseId + 2)
    let t1 = nowNs()

    for r in 0 ..< rounds:
      let deadSum = spawnDeadCycles(deadPerRound, r.int64 * 1000000 + 1)
      if deadSum <= 0:
        quit("Invalid deadSum in CyclicMixedGraph", 1)
      var st = buildScratch(1, scratchN)
      let ssum = sumScratch(st)
      if ssum != expectedScratch:
        quit("Scratch checksum mismatch in CyclicMixedGraph", 1)
      st = nil
      let gotLive = verifyLiveClusters(roots)
      if gotLive != expectedLive:
        quit("Live cluster checksum mismatch in CyclicMixedGraph", 1)
    let t2 = nowNs()

    for i in 0 ..< liveCount:
      roots[i] = nil
    roots = @[]
    GC_fullCollect()
    let t3 = nowNs()
    lastChecksum = expectedLive

    reportPhaseSample(t1 - t0, t2 - t1, t3 - t2)

  reportResult(samples, n, rounds, lastChecksum)

main()
