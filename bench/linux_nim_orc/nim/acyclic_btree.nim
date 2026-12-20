# Linux Nim ORC AcyclicBTree benchmark (matches bench/scale/talqor/acyclic_btree.tq).
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}`; `-d:manualAcyclic` is an
# optional secondary column quantifying unchecked manual pragmas.
import harness

when defined(manualAcyclic):
  type
    TreeNode {.acyclic.} = ref object
      val: int64
      left: TreeNode
      right: TreeNode
else:
  type
    TreeNode = ref object
      val: int64
      left: TreeNode
      right: TreeNode

proc buildTree(lo: int64, hi: int64): TreeNode =
  if lo > hi:
    return nil
  let mid = lo + (hi - lo) div 2
  let left = buildTree(lo, mid - 1)
  let right = buildTree(mid + 1, hi)
  return TreeNode(val: mid, left: left, right: right)

proc sumTree(root: TreeNode): int64 =
  if root.isNil:
    return 0
  var stack = newSeq[TreeNode](64)
  stack[0] = root
  var sp = 1
  var total = 0'i64
  while sp > 0:
    sp -= 1
    let node = stack[sp]
    stack[sp] = nil
    if not node.isNil:
      total += node.val
      let r = node.right
      if not r.isNil:
        stack[sp] = r
        sp += 1
      let l = node.left
      if not l.isNil:
        stack[sp] = l
        sp += 1
  return total

proc runOnce(n: int64, traversals: int, expected: int64) =
  var root = buildTree(1, n)
  for r in 0 ..< traversals:
    let got = sumTree(root)
    if got != expected:
      quit("Checksum mismatch in AcyclicBTree", 1)
  root = nil
  GC_fullCollect()

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let n = argOrDefault(3, 65535).int64
  let traversals = argOrDefault(4, 4)
  let expected = (n * (n + 1)) div 2

  for w in 0 ..< warmup:
    runOnce(n, traversals, expected)

  for s in 0 ..< samples:
    let t0 = nowNs()
    var root = buildTree(1, n)
    let t1 = nowNs()

    for r in 0 ..< traversals:
      let got = sumTree(root)
      if got != expected:
        quit("Checksum mismatch in AcyclicBTree", 1)
    let t2 = nowNs()

    root = nil
    GC_fullCollect()
    let t3 = nowNs()

    reportPhaseSample(t1 - t0, t2 - t1, t3 - t2)

  reportResult(samples, n.int, traversals, expected)

main()
