# Linux Nim ORC AcyclicRBTree benchmark (matches bench/scale/talqor/acyclic_rbtree.tq).
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}`.
import harness

when defined(manualAcyclic):
  type
    RBNode {.acyclic.} = ref object
      key: int64
      val: int64
      isRed: bool
      left: RBNode
      right: RBNode
else:
  type
    RBNode = ref object
      key: int64
      val: int64
      isRed: bool
      left: RBNode
      right: RBNode

proc isNodeRed(h: RBNode): bool =
  if h.isNil:
    return false
  return h.isRed

proc rotateLeft(h: RBNode): RBNode =
  let x = h.right
  if x.isNil:
    return h
  h.right = x.left
  x.left = h
  x.isRed = h.isRed
  h.isRed = true
  return x

proc rotateRight(h: RBNode): RBNode =
  let x = h.left
  if x.isNil:
    return h
  h.left = x.right
  x.right = h
  x.isRed = h.isRed
  h.isRed = true
  return x

proc flipColors(h: RBNode) =
  h.isRed = not h.isRed
  if not h.left.isNil:
    h.left.isRed = not h.left.isRed
  if not h.right.isNil:
    h.right.isRed = not h.right.isRed

proc rbInsertRec(h: RBNode, key: int64, val: int64): RBNode =
  if h.isNil:
    return RBNode(key: key, val: val, isRed: true, left: nil, right: nil)
  var cur = h
  if key < cur.key:
    cur.left = rbInsertRec(cur.left, key, val)
  elif key > cur.key:
    cur.right = rbInsertRec(cur.right, key, val)
  else:
    cur.val = val

  if isNodeRed(cur.right) and not isNodeRed(cur.left):
    cur = rotateLeft(cur)
  if not cur.left.isNil and cur.left.isRed and isNodeRed(cur.left.left):
    cur = rotateRight(cur)
  if isNodeRed(cur.left) and isNodeRed(cur.right):
    flipColors(cur)
  return cur

proc rbInsert(root: RBNode, key: int64, val: int64): RBNode =
  let r = rbInsertRec(root, key, val)
  r.isRed = false
  return r

proc rbGet(root: RBNode, key: int64): int64 =
  var cur = root
  while not cur.isNil:
    if key < cur.key:
      cur = cur.left
    elif key > cur.key:
      cur = cur.right
    else:
      return cur.val
  return -1

proc checkBlackHeight(h: RBNode): int =
  if h.isNil:
    return 1
  if h.isRed:
    if isNodeRed(h.left) or isNodeRed(h.right):
      return -1
  let lb = checkBlackHeight(h.left)
  if lb < 0:
    return -1
  let rb = checkBlackHeight(h.right)
  if rb < 0 or lb != rb:
    return -1
  if h.isRed:
    return lb
  return lb + 1

proc pickCoprimeStep(n: int64): int64 =
  let p1 = 1000003'i64
  if (n mod p1) != 0:
    return p1
  return 1000033'i64

proc buildRBTree(n: int64): RBNode =
  var root: RBNode = nil
  let step = pickCoprimeStep(n)
  for i in 0'i64 ..< n:
    let k = ((i * step) mod n) + 1
    root = rbInsert(root, k, k)
  return root

proc lookupSweep(root: RBNode, n: int64): int64 =
  let step = pickCoprimeStep(n)
  var total = 0'i64
  for i in 0'i64 ..< n:
    let k = ((i * step) mod n) + 1
    let v = rbGet(root, k)
    if v != k:
      quit("Lookup mismatch in AcyclicRBTree", 1)
    total += v
  return total

proc runOnce(n: int64, lookups: int, expected: int64) =
  var root = buildRBTree(n)
  if checkBlackHeight(root) < 1:
    quit("Red-Black invariant failed in AcyclicRBTree", 1)
  for r in 0 ..< lookups:
    let got = lookupSweep(root, n)
    if got != expected:
      quit("Checksum mismatch in AcyclicRBTree", 1)
  root = nil
  GC_fullCollect()

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let n = argOrDefault(3, 50000).int64
  let lookups = argOrDefault(4, 2)
  let expected = (n * (n + 1)) div 2

  for w in 0 ..< warmup:
    runOnce(n, lookups, expected)

  for s in 0 ..< samples:
    let t0 = nowNs()
    var root = buildRBTree(n)
    let t1 = nowNs()

    if checkBlackHeight(root) < 1:
      quit("Red-Black invariant failed in AcyclicRBTree", 1)
    for r in 0 ..< lookups:
      let got = lookupSweep(root, n)
      if got != expected:
        quit("Checksum mismatch in AcyclicRBTree", 1)
    let t2 = nowNs()

    root = nil
    GC_fullCollect()
    let t3 = nowNs()

    reportPhaseSample(t1 - t0, t2 - t1, t3 - t2)

  reportResult(samples, n.int, lookups, expected)

main()
