# Shared SOM Random LCG (seed = 74755), matching bench/awfy/talqor/som/random.tq.
type
  Random* = ref object
    seed*: int

proc newRandom*(): Random =
  Random(seed: 74755)

proc next*(self: Random): int =
  self.seed = ((self.seed * 1309) + 13849) and 65535
  return self.seed
