# Linux Nim ORC Towers benchmark (13 disks, checksum = 8191).
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}`.
import harness

when defined(manualAcyclic):
  type
    TowersDisk {.acyclic.} = ref object
      size: int
      next: TowersDisk
else:
  type
    TowersDisk = ref object
      size: int
      next: TowersDisk

type
  Towers = ref object
    piles: seq[TowersDisk]
    movesDone: int

proc pushDisk(self: Towers, disk: TowersDisk, pile: int) =
  let top = self.piles[pile]
  if not top.isNil and disk.size >= top.size:
    quit("Cannot put a big disk on a smaller one", 1)
  disk.next = top
  self.piles[pile] = disk

proc popDiskFrom(self: Towers, pile: int): TowersDisk =
  let top = self.piles[pile]
  if top.isNil:
    quit("Attempting to remove a disk from an empty pile", 1)
  self.piles[pile] = top.next
  top.next = nil
  return top

proc moveTopDisk(self: Towers, fromPile: int, toPile: int) =
  self.pushDisk(self.popDiskFrom(fromPile), toPile)
  self.movesDone += 1

proc buildTowerAt(self: Towers, pile: int, disks: int) =
  for i in countdown(disks, 0):
    self.pushDisk(TowersDisk(size: i, next: nil), pile)

proc moveDisks(self: Towers, disks: int, fromPile: int, toPile: int) =
  if disks == 1:
    self.moveTopDisk(fromPile, toPile)
  else:
    let otherPile = 3 - fromPile - toPile
    self.moveDisks(disks - 1, fromPile, otherPile)
    self.moveTopDisk(fromPile, toPile)
    self.moveDisks(disks - 1, otherPile, toPile)

proc benchmark(self: Towers): int =
  self.piles = newSeq[TowersDisk](3)
  self.buildTowerAt(0, 13)
  self.movesDone = 0
  self.moveDisks(13, 0, 1)
  return self.movesDone

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let batch = argOrDefault(3, 50)
  let bench = Towers(piles: newSeq[TowersDisk](3), movesDone: 0)
  var last = 0'i64

  for w in 0 ..< warmup:
    for b in 0 ..< batch:
      let res = bench.benchmark()
      if res != 8191:
        quit("Checksum mismatch during warmup in Towers", 1)
    GC_fullCollect()

  for s in 0 ..< samples:
    let t0 = nowNs()
    for b in 0 ..< batch:
      let res = bench.benchmark()
      if res != 8191:
        quit("Checksum mismatch in Towers", 1)
      last = res.int64
    GC_fullCollect()
    let t1 = nowNs()
    reportSample(t1 - t0, batch)

  reportResult(samples, batch, 1, last)

main()
