# Linux Nim ORC Storage benchmark (depth = 7, checksum = 5461).
# Parity: heap `ref object` nodes containing `seq[ArrayTree]` (matches cpp_arc & Talqor class/list).
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}`; `-d:manualAcyclic` is an
# optional secondary column quantifying unchecked manual pragmas.
import harness, som_random

when defined(manualAcyclic):
  type
    ArrayTree {.acyclic.} = ref object
      children: seq[ArrayTree]
else:
  type
    ArrayTree = ref object
      children: seq[ArrayTree]

type
  Storage = ref object
    count: int

proc buildTreeDepth(self: Storage, depth: int, rng: Random): ArrayTree =
  self.count += 1
  if depth == 1:
    return ArrayTree(children: newSeq[ArrayTree]((rng.next() mod 10) + 1))
  var arr = newSeq[ArrayTree](4)
  for i in 0 ..< 4:
    arr[i] = self.buildTreeDepth(depth - 1, rng)
  return ArrayTree(children: arr)

proc benchmark(self: Storage): int =
  let rng = newRandom()
  self.count = 0
  let root = self.buildTreeDepth(7, rng)
  if root.isNil:
    quit("Unexpected nil root in Storage", 1)
  return self.count

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let batch = argOrDefault(3, 50)
  let bench = Storage(count: 0)
  var last = 0'i64

  for w in 0 ..< warmup:
    for b in 0 ..< batch:
      let res = bench.benchmark()
      if res != 5461:
        quit("Checksum mismatch during warmup in Storage", 1)
    GC_fullCollect()

  for s in 0 ..< samples:
    let t0 = nowNs()
    for b in 0 ..< batch:
      let res = bench.benchmark()
      if res != 5461:
        quit("Checksum mismatch in Storage", 1)
      last = res.int64
    GC_fullCollect()
    let t1 = nowNs()
    reportSample(t1 - t0, batch)

  reportResult(samples, batch, 1, last)

main()
