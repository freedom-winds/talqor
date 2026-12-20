# Linux Nim ORC DeltaBlue benchmark (matches bench/awfy/talqor/deltablue.tq).
# Single inheritance (`ref object of RootObj` + `method` virtual dispatch) with cyclic
# Variable <-> Constraint strong references. Primary baseline uses default `--mm:orc`
# WITHOUT `{.acyclic.}` pragma.
import harness

type
  StrengthSym = enum
    ssAbsoluteStrongest, ssRequired, ssStrongPreferred, ssPreferred,
    ssStrongDefault, ssDefault, ssWeakDefault, ssAbsoluteWeakest

  Direction = enum
    dirNone, dirForward, dirBackward

  Strength = object
    value: int

proc strengthValue(sym: StrengthSym): int =
  case sym
  of ssAbsoluteStrongest: -10000
  of ssRequired: -800
  of ssStrongPreferred: -600
  of ssPreferred: -400
  of ssStrongDefault: -200
  of ssDefault: 0
  of ssWeakDefault: 500
  of ssAbsoluteWeakest: 10000

proc newStrength(sym: StrengthSym): Strength =
  Strength(value: strengthValue(sym))

proc sameAs(a, b: Strength): bool = a.value == b.value
proc stronger(a, b: Strength): bool = a.value < b.value
proc weaker(a, b: Strength): bool = a.value > b.value
proc weakest(a, b: Strength): Strength =
  if b.weaker(a): b else: a

type
  AbstractConstraint = ref object of RootObj
    strength: Strength

  Variable = ref object
    value: int
    constraints: seq[AbstractConstraint]
    determinedBy: AbstractConstraint
    mark: int
    walkStrength: Strength
    stay: bool

  Planner = ref object
    currentMark: int

  BinaryConstraint = ref object of AbstractConstraint
    v1: Variable
    v2: Variable
    direction: Direction

  UnaryConstraint = ref object of AbstractConstraint
    output: Variable
    satisfied: bool

  EditConstraint = ref object of UnaryConstraint
  StayConstraint = ref object of UnaryConstraint
  EqualityConstraint = ref object of BinaryConstraint

  ScaleConstraint = ref object of BinaryConstraint
    scale: Variable
    offset: Variable

proc newVariable(val: int): Variable =
  Variable(
    value: val,
    constraints: @[],
    determinedBy: nil,
    mark: 0,
    walkStrength: newStrength(ssAbsoluteWeakest),
    stay: true,
  )

proc addConstraint(self: Variable, c: AbstractConstraint) =
  self.constraints.add(c)

proc removeConstraint(self: Variable, c: AbstractConstraint) =
  var next: seq[AbstractConstraint] = @[]
  for i in 0 ..< self.constraints.len:
    if self.constraints[i] != c:
      next.add(self.constraints[i])
  self.constraints = next
  if self.determinedBy == c:
    self.determinedBy = nil

method isInput(self: AbstractConstraint): bool {.base.} = false
method isSatisfied(self: AbstractConstraint): bool {.base.} = false
method addToGraph(self: AbstractConstraint) {.base.} = discard
method removeFromGraph(self: AbstractConstraint) {.base.} = discard
method chooseMethod(self: AbstractConstraint, mark: int) {.base.} = discard
method execute(self: AbstractConstraint) {.base.} = discard
method markInputs(self: AbstractConstraint, mark: int) {.base.} = discard
method inputsKnown(self: AbstractConstraint, mark: int): bool {.base.} = true
method markUnsatisfied(self: AbstractConstraint) {.base.} = discard
method getOutput(self: AbstractConstraint): Variable {.base.} = nil
method recalculate(self: AbstractConstraint) {.base.} = discard

proc incrementalAdd(self: Planner, c: AbstractConstraint)
proc incrementalRemove(self: Planner, c: AbstractConstraint)
proc addPropagate(self: Planner, c: AbstractConstraint, mark: int): bool

proc addConstraint(self: AbstractConstraint, planner: Planner) =
  self.addToGraph()
  planner.incrementalAdd(self)

proc destroyConstraint(self: AbstractConstraint, planner: Planner) =
  if self.isSatisfied():
    planner.incrementalRemove(self)
  self.removeFromGraph()

proc satisfy(self: AbstractConstraint, mark: int, planner: Planner): AbstractConstraint =
  self.chooseMethod(mark)
  if self.isSatisfied():
    self.markInputs(mark)
    let outVar = self.getOutput()
    if outVar.isNil:
      quit("satisfied constraint missing output", 1)
    let overridden = outVar.determinedBy
    if not overridden.isNil:
      overridden.markUnsatisfied()
    outVar.determinedBy = self
    if not planner.addPropagate(self, mark):
      quit("Cycle encountered", 1)
    outVar.mark = mark
    return overridden
  if self.strength.sameAs(newStrength(ssRequired)):
    quit("Could not satisfy a required constraint", 1)
  return nil

method isSatisfied(self: BinaryConstraint): bool = self.direction != dirNone

method addToGraph(self: BinaryConstraint) =
  self.v1.addConstraint(self)
  self.v2.addConstraint(self)
  self.direction = dirNone

method removeFromGraph(self: BinaryConstraint) =
  self.v1.removeConstraint(self)
  self.v2.removeConstraint(self)
  self.direction = dirNone

method chooseMethod(self: BinaryConstraint, mark: int) =
  if self.v1.mark == mark:
    if self.v2.mark != mark and self.strength.stronger(self.v2.walkStrength):
      self.direction = dirForward
    else:
      self.direction = dirNone
    return
  if self.v2.mark == mark:
    if self.v1.mark != mark and self.strength.stronger(self.v1.walkStrength):
      self.direction = dirBackward
    else:
      self.direction = dirNone
    return
  if self.v1.walkStrength.weaker(self.v2.walkStrength):
    if self.strength.stronger(self.v1.walkStrength):
      self.direction = dirBackward
    else:
      self.direction = dirNone
    return
  if self.strength.stronger(self.v2.walkStrength):
    self.direction = dirForward
  else:
    self.direction = dirNone

method markInputs(self: BinaryConstraint, mark: int) =
  if self.direction == dirForward:
    self.v1.mark = mark
  else:
    self.v2.mark = mark

method inputsKnown(self: BinaryConstraint, mark: int): bool =
  let inp = if self.direction == dirForward: self.v1 else: self.v2
  return inp.mark == mark or inp.stay or inp.determinedBy.isNil

method markUnsatisfied(self: BinaryConstraint) =
  self.direction = dirNone

method getOutput(self: BinaryConstraint): Variable =
  if self.direction == dirForward: self.v2 else: self.v1

method recalculate(self: BinaryConstraint) =
  let inp = if self.direction == dirForward: self.v1 else: self.v2
  let outVar = if self.direction == dirForward: self.v2 else: self.v1
  outVar.walkStrength = self.strength.weakest(inp.walkStrength)
  outVar.stay = inp.stay
  if outVar.stay:
    self.execute()

method isSatisfied(self: UnaryConstraint): bool = self.satisfied

method addToGraph(self: UnaryConstraint) =
  self.output.addConstraint(self)
  self.satisfied = false

method removeFromGraph(self: UnaryConstraint) =
  self.output.removeConstraint(self)
  self.satisfied = false

method chooseMethod(self: UnaryConstraint, mark: int) =
  self.satisfied = self.output.mark != mark and self.strength.stronger(self.output.walkStrength)

method markUnsatisfied(self: UnaryConstraint) =
  self.satisfied = false

method getOutput(self: UnaryConstraint): Variable = self.output

method recalculate(self: UnaryConstraint) =
  self.output.walkStrength = self.strength
  self.output.stay = not self.isInput()
  if self.output.stay:
    self.execute()

method isInput(self: EditConstraint): bool = true

method execute(self: EqualityConstraint) =
  if self.direction == dirForward:
    self.v2.value = self.v1.value
  else:
    self.v1.value = self.v2.value

method addToGraph(self: ScaleConstraint) =
  self.v1.addConstraint(self)
  self.v2.addConstraint(self)
  self.scale.addConstraint(self)
  self.offset.addConstraint(self)
  self.direction = dirNone

method removeFromGraph(self: ScaleConstraint) =
  self.v1.removeConstraint(self)
  self.v2.removeConstraint(self)
  self.scale.removeConstraint(self)
  self.offset.removeConstraint(self)
  self.direction = dirNone

method execute(self: ScaleConstraint) =
  if self.direction == dirForward:
    self.v2.value = self.v1.value * self.scale.value + self.offset.value
  else:
    self.v1.value = (self.v2.value - self.offset.value) div self.scale.value

method markInputs(self: ScaleConstraint, mark: int) =
  if self.direction == dirForward:
    self.v1.mark = mark
  else:
    self.v2.mark = mark
  self.scale.mark = mark
  self.offset.mark = mark

method inputsKnown(self: ScaleConstraint, mark: int): bool =
  let inp = if self.direction == dirForward: self.v1 else: self.v2
  let s = self.scale
  let o = self.offset
  return (inp.mark == mark or inp.stay or inp.determinedBy.isNil) and
    (s.mark == mark or s.stay or s.determinedBy.isNil) and
    (o.mark == mark or o.stay or o.determinedBy.isNil)

method recalculate(self: ScaleConstraint) =
  let inp = if self.direction == dirForward: self.v1 else: self.v2
  let outVar = if self.direction == dirForward: self.v2 else: self.v1
  outVar.walkStrength = self.strength.weakest(inp.walkStrength)
  outVar.stay = inp.stay and self.scale.stay and self.offset.stay
  if outVar.stay:
    self.execute()

proc newEditConstraint(v: Variable, sym: StrengthSym, planner: Planner): EditConstraint =
  let c = EditConstraint(strength: newStrength(sym), output: v, satisfied: false)
  c.addConstraint(planner)
  return c

proc newStayConstraint(v: Variable, sym: StrengthSym, planner: Planner): StayConstraint =
  let c = StayConstraint(strength: newStrength(sym), output: v, satisfied: false)
  c.addConstraint(planner)
  return c

proc newEqualityConstraint(v1, v2: Variable, sym: StrengthSym, planner: Planner): EqualityConstraint =
  let c = EqualityConstraint(strength: newStrength(sym), v1: v1, v2: v2, direction: dirNone)
  c.addConstraint(planner)
  return c

proc newScaleConstraint(src, scale, offset, dst: Variable, sym: StrengthSym, planner: Planner): ScaleConstraint =
  let c = ScaleConstraint(
    strength: newStrength(sym),
    v1: src,
    v2: dst,
    direction: dirNone,
    scale: scale,
    offset: offset,
  )
  c.addConstraint(planner)
  return c

proc newMark(self: Planner): int =
  self.currentMark += 1
  return self.currentMark

proc incrementalAdd(self: Planner, c: AbstractConstraint) =
  let mark = self.newMark()
  var overridden = c.satisfy(mark, self)
  while not overridden.isNil:
    overridden = overridden.satisfy(mark, self)

proc addConstraintsConsumingTo(v: Variable, coll: var seq[AbstractConstraint]) =
  let det = v.determinedBy
  for i in 0 ..< v.constraints.len:
    let c = v.constraints[i]
    if c != det and c.isSatisfied():
      coll.add(c)

proc removePropagateFrom(self: Planner, outVar: Variable): seq[AbstractConstraint] =
  var unsatisfied: seq[AbstractConstraint] = @[]
  outVar.determinedBy = nil
  outVar.walkStrength = newStrength(ssAbsoluteWeakest)
  outVar.stay = true
  var todo: seq[Variable] = @[outVar]
  var head = 0
  while head < todo.len:
    let v = todo[head]
    head += 1
    for i in 0 ..< v.constraints.len:
      let c = v.constraints[i]
      if not c.isSatisfied():
        unsatisfied.add(c)
    let det = v.determinedBy
    for i in 0 ..< v.constraints.len:
      let c = v.constraints[i]
      if c != det and c.isSatisfied():
        c.recalculate()
        let co = c.getOutput()
        if not co.isNil:
          todo.add(co)
  for i in 1 ..< unsatisfied.len:
    let key = unsatisfied[i]
    var j = i - 1
    while j >= 0 and key.strength.stronger(unsatisfied[j].strength):
      unsatisfied[j + 1] = unsatisfied[j]
      j -= 1
    unsatisfied[j + 1] = key
  return unsatisfied

proc incrementalRemove(self: Planner, c: AbstractConstraint) =
  let outVar = c.getOutput()
  c.markUnsatisfied()
  c.removeFromGraph()
  if outVar.isNil:
    return
  let unsatisfied = self.removePropagateFrom(outVar)
  for i in 0 ..< unsatisfied.len:
    self.incrementalAdd(unsatisfied[i])

proc extractPlan(self: Planner, editC: AbstractConstraint): seq[AbstractConstraint] =
  var sources: seq[AbstractConstraint] = @[]
  if editC.isInput() and editC.isSatisfied():
    sources.add(editC)
  let mark = self.newMark()
  var plan: seq[AbstractConstraint] = @[]
  var head = 0
  while head < sources.len:
    let c = sources[head]
    head += 1
    let outVar = c.getOutput()
    if not outVar.isNil and outVar.mark != mark and c.inputsKnown(mark):
      plan.add(c)
      outVar.mark = mark
      addConstraintsConsumingTo(outVar, sources)
  return plan

proc addPropagate(self: Planner, c: AbstractConstraint, mark: int): bool =
  var todo: seq[AbstractConstraint] = @[c]
  var head = 0
  while head < todo.len:
    let d = todo[head]
    head += 1
    let outVar = d.getOutput()
    if not outVar.isNil:
      if outVar.mark == mark:
        self.incrementalRemove(c)
        return false
      d.recalculate()
      addConstraintsConsumingTo(outVar, todo)
  return true

proc change(self: Planner, v: Variable, newValue: int) =
  let editC = newEditConstraint(v, ssPreferred, self)
  let plan = self.extractPlan(editC)
  for k in 0 ..< 10:
    v.value = newValue
    for i in 0 ..< plan.len:
      plan[i].execute()
  editC.destroyConstraint(self)

proc chainTest(n: int) =
  let planner = Planner(currentMark: 1)
  var variables: seq[Variable] = @[]
  for i in 0 .. n:
    variables.add(newVariable(0))
  for i in 0 ..< n:
    discard newEqualityConstraint(variables[i], variables[i + 1], ssRequired, planner)
  discard newStayConstraint(variables[n], ssStrongDefault, planner)
  let editC = newEditConstraint(variables[0], ssPreferred, planner)
  let plan = planner.extractPlan(editC)
  for i in 0 ..< 100:
    variables[0].value = i
    for j in 0 ..< plan.len:
      plan[j].execute()
    if variables[n].value != i:
      quit("Chain test failed!", 1)
  editC.destroyConstraint(planner)

proc projectionTest(n: int) =
  let planner = Planner(currentMark: 1)
  var dests: seq[Variable] = @[]
  let scale = newVariable(10)
  let offset = newVariable(1000)
  var src: Variable = nil
  var dst: Variable = nil
  for i in 1 .. n:
    let s = newVariable(i)
    let d = newVariable(i)
    src = s
    dst = d
    dests.add(d)
    discard newStayConstraint(s, ssDefault, planner)
    discard newScaleConstraint(s, scale, offset, d, ssRequired, planner)
  if src.isNil or dst.isNil:
    return
  planner.change(src, 17)
  if dst.value != 1170:
    quit("Projection test 1 failed!", 1)
  planner.change(dst, 1050)
  if src.value != 5:
    quit("Projection test 2 failed!", 1)
  planner.change(scale, 5)
  for i in 0 ..< (n - 1):
    if dests[i].value != (i + 1) * 5 + 1000:
      quit("Projection test 3 failed!", 1)
  planner.change(offset, 2000)
  for i in 0 ..< (n - 1):
    if dests[i].value != (i + 1) * 5 + 2000:
      quit("Projection test 4 failed!", 1)

proc innerBenchmarkLoop(innerIterations: int): int64 =
  chainTest(innerIterations)
  projectionTest(innerIterations)
  return 1'i64

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let batch = argOrDefault(3, 5)
  let innerParam = argOrDefault(4, 1200)
  var last = 0'i64

  for w in 0 ..< warmup:
    for b in 0 ..< batch:
      discard innerBenchmarkLoop(innerParam)
    GC_fullCollect()

  for s in 0 ..< samples:
    let t0 = nowNs()
    for b in 0 ..< batch:
      last = innerBenchmarkLoop(innerParam)
    GC_fullCollect()
    let t1 = nowNs()
    reportSample(t1 - t0, batch)

  reportResult(samples, batch, innerParam, last)

main()
