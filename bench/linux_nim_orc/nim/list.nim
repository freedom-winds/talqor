# Linux Nim ORC List benchmark (tail(15, 10, 6).length() == 10).
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}`.
import harness

when defined(manualAcyclic):
  type
    Element {.acyclic.} = ref object
      val: int
      next: Element
else:
  type
    Element = ref object
      val: int
      next: Element

proc length(self: Element): int =
  if self.next.isNil:
    return 1
  return 1 + self.next.length()

proc makeList(length: int): Element =
  if length == 0:
    return nil
  let e = Element(val: length, next: makeList(length - 1))
  return e

proc isShorterThan(x: Element, y: Element): bool =
  var xTail = x
  var yTail = y
  while not yTail.isNil:
    if xTail.isNil:
      return true
    xTail = xTail.next
    yTail = yTail.next
  return false

proc tail(x: Element, y: Element, z: Element): Element =
  if isShorterThan(y, x) and not x.isNil and not y.isNil and not z.isNil:
    return tail(
      tail(x.next, y, z),
      tail(y.next, z, x),
      tail(z.next, x, y),
    )
  return z

proc benchmark(): int =
  let res = tail(makeList(15), makeList(10), makeList(6))
  if res.isNil:
    return 0
  return res.length()

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let batch = argOrDefault(3, 300)
  var last = 0'i64

  for w in 0 ..< warmup:
    for b in 0 ..< batch:
      let res = benchmark()
      if res != 10:
        quit("Checksum mismatch during warmup in List", 1)
    GC_fullCollect()

  for s in 0 ..< samples:
    let t0 = nowNs()
    for b in 0 ..< batch:
      let res = benchmark()
      if res != 10:
        quit("Checksum mismatch in List", 1)
      last = res.int64
    GC_fullCollect()
    let t1 = nowNs()
    reportSample(t1 - t0, batch)

  reportResult(samples, batch, 1, last)

main()
