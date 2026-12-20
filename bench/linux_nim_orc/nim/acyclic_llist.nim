# Linux Nim ORC AcyclicLList benchmark (matches bench/scale/talqor/acyclic_llist.tq).
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}`.
import harness

when defined(manualAcyclic):
  type
    ListNode {.acyclic.} = ref object
      val: int64
      next: ListNode
else:
  type
    ListNode = ref object
      val: int64
      next: ListNode

proc buildList(n: int64): ListNode =
  var head: ListNode = nil
  for i in countdown(n, 1'i64):
    head = ListNode(val: i, next: head)
  return head

proc sumList(head: ListNode): int64 =
  var total = 0'i64
  var cur = head
  while not cur.isNil:
    total += cur.val
    cur = cur.next
  return total

proc reverseList(head: ListNode): ListNode =
  var prev: ListNode = nil
  var cur = head
  while not cur.isNil:
    let nxt = cur.next
    cur.next = prev
    prev = cur
    cur = nxt
  return prev

proc unlinkList(head: ListNode) =
  var cur = head
  while not cur.isNil:
    let nxt = cur.next
    cur.next = nil
    cur = nxt

proc runOnce(n: int64, rounds: int, expected: int64) =
  var head = buildList(n)
  for r in 0 ..< rounds:
    let got = sumList(head)
    if got != expected:
      quit("Checksum mismatch in AcyclicLList", 1)
    head = reverseList(head)
  unlinkList(head)
  head = nil
  GC_fullCollect()

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let n = argOrDefault(3, 100000).int64
  let rounds = argOrDefault(4, 4)
  let expected = (n * (n + 1)) div 2

  for w in 0 ..< warmup:
    runOnce(n, rounds, expected)

  for s in 0 ..< samples:
    let t0 = nowNs()
    var head = buildList(n)
    let t1 = nowNs()

    for r in 0 ..< rounds:
      let got = sumList(head)
      if got != expected:
        quit("Checksum mismatch in AcyclicLList", 1)
      head = reverseList(head)
    let t2 = nowNs()

    unlinkList(head)
    head = nil
    GC_fullCollect()
    let t3 = nowNs()

    reportPhaseSample(t1 - t0, t2 - t1, t3 - t2)

  reportResult(samples, n.int, rounds, expected)

main()
