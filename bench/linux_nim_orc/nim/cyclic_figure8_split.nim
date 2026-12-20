# Linux Nim ORC CyclicFigure8Split benchmark (matches bench/scale/talqor/cyclic_figure8_split.tq).
# Strong cyclic `ref object` pointers; NO `{.acyclic.}` pragma.
import harness

type
  FigNode = ref object
    id: int64
    next: FigNode
    bridge: FigNode

proc makeFigure8(baseId: int64): FigNode =
  let a = FigNode(id: baseId)
  let b = FigNode(id: baseId + 1)
  let c = FigNode(id: baseId + 2)
  let d = FigNode(id: baseId + 3)
  let e = FigNode(id: baseId + 4)

  a.next = b
  b.next = c
  c.next = a

  d.next = e
  e.next = d

  b.bridge = d
  d.bridge = b
  return a

proc severBridges(roots: seq[FigNode]) =
  for i in 0 ..< roots.len:
    let a = roots[i]
    if not a.isNil:
      let b = a.next
      if not b.isNil:
        let d = b.bridge
        if not d.isNil:
          d.bridge = nil
        b.bridge = nil

proc verifySurvivingLeftLobes(roots: seq[FigNode], startIdx: int): int64 =
  var total = 0'i64
  for i in startIdx ..< roots.len:
    let a = roots[i]
    if a.isNil:
      quit("Missing live figure-8 left lobe", 1)
    let b = a.next
    if b.isNil:
      quit("Broken left lobe a.next after bridge split", 1)
    let c = b.next
    if c.isNil:
      quit("Broken left lobe b.next after bridge split", 1)
    let back = c.next
    if back.isNil or back.id != a.id:
      quit("Broken left lobe c.next after bridge split", 1)
    total += a.id + b.id + c.id
  return total

proc expectedLeftSum(startIdx: int, count: int): int64 =
  var total = 0'i64
  for i in startIdx ..< count:
    let baseId = i.int64 * 5 + 1
    total += baseId + (baseId + 1) + (baseId + 2)
  return total

proc runOnce(k: int, waves: int): int64 =
  var roots = newSeq[FigNode](k)
  for i in 0 ..< k:
    roots[i] = makeFigure8(i.int64 * 5 + 1)

  GC_fullCollect()
  severBridges(roots)
  GC_fullCollect()

  let expAll = expectedLeftSum(0, k)
  if verifySurvivingLeftLobes(roots, 0) != expAll:
    quit("Left lobe checksum failed after bridge severing", 1)

  let chunk = max(1, (k + waves - 1) div waves)
  var dropped = 0
  for w in 0 ..< waves:
    let endIdx = min(k, dropped + chunk)
    for i in dropped ..< endIdx:
      roots[i] = nil
    dropped = endIdx
    GC_fullCollect()
    if dropped < k:
      if verifySurvivingLeftLobes(roots, dropped) != expectedLeftSum(dropped, k):
        quit("Surviving left lobe checksum failed mid-wave", 1)

  roots = @[]
  GC_fullCollect()
  return expAll

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let n = argOrDefault(3, 10000)
  let waves = max(1, argOrDefault(4, 3))
  let k = max(1, n div 5)
  let expAll = expectedLeftSum(0, k)

  for w in 0 ..< warmup:
    discard runOnce(k, waves)

  for s in 0 ..< samples:
    let t0 = nowNs()
    var roots = newSeq[FigNode](k)
    for i in 0 ..< k:
      roots[i] = makeFigure8(i.int64 * 5 + 1)
    let t1 = nowNs()

    GC_fullCollect()
    severBridges(roots)
    GC_fullCollect()
    if verifySurvivingLeftLobes(roots, 0) != expAll:
      quit("Left lobe checksum failed after bridge severing", 1)
    let t2 = nowNs()

    let chunk = max(1, (k + waves - 1) div waves)
    var dropped = 0
    for w in 0 ..< waves:
      let endIdx = min(k, dropped + chunk)
      for i in dropped ..< endIdx:
        roots[i] = nil
      dropped = endIdx
      GC_fullCollect()
      if dropped < k:
        if verifySurvivingLeftLobes(roots, dropped) != expectedLeftSum(dropped, k):
          quit("Surviving left lobe checksum failed mid-wave", 1)
    roots = @[]
    GC_fullCollect()
    let t3 = nowNs()

    reportPhaseSample(t1 - t0, t2 - t1, t3 - t2)

  reportResult(samples, n, waves, expAll)

main()
