# Linux Nim ORC AdversarialStoreHeavy benchmark (matches bench/scale/talqor/adversarial_store_heavy.tq).
# Strong cyclic `ref object` pool; NO `{.acyclic.}` pragma.
import harness

type
  GraphNode = ref object
    id: int64
    a: GraphNode
    b: GraphNode

proc buildPool(p: int): seq[GraphNode] =
  var nodes = newSeq[GraphNode](p)
  for i in 0 ..< p:
    nodes[i] = GraphNode(id: i.int64)
  for i in 0 ..< p:
    nodes[i].a = nodes[(i + 1) mod p]
    nodes[i].b = nodes[(i + 7) mod p]
  return nodes

proc runChurn(nodes: seq[GraphNode], p: int, rhoPct: int): int64 =
  let ops = p * 20
  var rng = 123456789'i64
  var acc = 0'i64
  let p64 = p.int64

  for t in 0 ..< ops:
    rng = ((rng * 1664525'i64) + 1013904223'i64) and 2147483647'i64
    let u = (rng mod p64).int
    rng = ((rng * 1664525'i64) + 1013904223'i64) and 2147483647'i64
    let v = (rng mod p64).int

    if (t mod 100) < rhoPct:
      let nu = nodes[u]
      let nv = nodes[v]
      nu.a = nv
      if (t and 1) == 0:
        nv.b = nu
      acc = (acc + nu.id + nv.id) and 1073741823'i64
    else:
      var cur: GraphNode = nodes[u]
      for h in 0 ..< 4:
        if not cur.isNil:
          acc = (acc + cur.id) and 1073741823'i64
          if (h and 1) == 0:
            cur = cur.a
          else:
            cur = cur.b
  return acc

proc verifyPoolIntegrity(nodes: seq[GraphNode], p: int) =
  var idSum = 0'i64
  for i in 0 ..< p:
    let node = nodes[i]
    if node.id != i.int64:
      quit("Pool node corruption in AdversarialStoreHeavy", 1)
    idSum += node.id
  let expectedSum = (p.int64 * (p.int64 - 1)) div 2
  if idSum != expectedSum:
    quit("Pool sum mismatch in AdversarialStoreHeavy", 1)

proc clearPool(nodes: seq[GraphNode], p: int) =
  for i in 0 ..< p:
    nodes[i].a = nil
    nodes[i].b = nil

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let p = argOrDefault(3, 10000)
  let rhoPct = argOrDefault(4, 100)
  var refAcc = -1'i64

  for w in 0 ..< warmup:
    var nodes = buildPool(p)
    let acc = runChurn(nodes, p, rhoPct)
    verifyPoolIntegrity(nodes, p)
    if refAcc < 0:
      refAcc = acc
    elif acc != refAcc:
      quit("Non-deterministic checksum during warmup in AdversarialStoreHeavy", 1)
    clearPool(nodes, p)
    nodes = @[]
    GC_fullCollect()

  for s in 0 ..< samples:
    let t0 = nowNs()
    var nodes = buildPool(p)
    let t1 = nowNs()

    let acc = runChurn(nodes, p, rhoPct)
    verifyPoolIntegrity(nodes, p)
    if refAcc < 0:
      refAcc = acc
    elif acc != refAcc:
      quit("Non-deterministic checksum in AdversarialStoreHeavy", 1)
    let t2 = nowNs()

    clearPool(nodes, p)
    nodes = @[]
    GC_fullCollect()
    let t3 = nowNs()

    reportPhaseSample(t1 - t0, t2 - t1, t3 - t2)

  reportResult(samples, p, rhoPct, refAcc)

main()
