# Linux Nim ORC Havlak benchmark (matches bench/awfy/talqor/havlak.tq).
# inner=1 -> 1605 loops, 5213 nodes; cyclic CFG + LoopStructureGraph + UnionFindNode.
# Primary baseline uses default `--mm:orc` WITHOUT `{.acyclic.}` pragma.
import harness

const
  Unvisited = 2147483647'i64
  MaxNonBackPreds = 32768

type
  BasicBlockClass = enum
    bbcTop, bbcNonHeader, bbcReducible, bbcSelfLoop, bbcIrreducible, bbcDead, bbcLast

  BasicBlock = ref object
    name: int
    inEdges: seq[BasicBlock]
    outEdges: seq[BasicBlock]

  BasicBlockEdge = ref object
    fromBb: BasicBlock
    toBb: BasicBlock

  ControlFlowGraph = ref object
    startBasicBlock: BasicBlock
    basicBlocks: seq[BasicBlock]
    edgeList: seq[BasicBlockEdge]
    numCreated: int

  IntSet = ref object
    items: seq[int]

  SimpleLoop = ref object
    isReducible: bool
    parent: SimpleLoop
    isRoot: bool
    nestingLevel: int
    depthLevel: int
    counter: int
    basicBlocks: seq[BasicBlock]
    children: seq[SimpleLoop]
    header: BasicBlock

  LoopStructureGraph = ref object
    loopCounter: int
    loops: seq[SimpleLoop]
    root: SimpleLoop

  UnionFindNode = ref object
    parent: UnionFindNode
    bb: BasicBlock
    dfsNumber: int
    loop: SimpleLoop

  IdDictEntry = ref object
    hash: int
    key: BasicBlock
    val: int64
    next: IdDictEntry

  IdentityDict = ref object
    buckets: seq[IdDictEntry]
    size: int

  HavlakLoopFinder = ref object
    cfg: ControlFlowGraph
    lsg: LoopStructureGraph
    nonBackPreds: seq[IntSet]
    backPreds: seq[seq[int]]
    number: IdentityDict
    header: seq[int]
    bbType: seq[BasicBlockClass]
    last: seq[int]
    nodes: seq[UnionFindNode]

  LoopTesterApp = ref object
    cfg: ControlFlowGraph
    lsg: LoopStructureGraph

proc getNumPred(self: BasicBlock): int = self.inEdges.len
proc addOutEdge(self: BasicBlock, target: BasicBlock) = self.outEdges.add(target)
proc addInEdge(self: BasicBlock, src: BasicBlock) = self.inEdges.add(src)

proc createNode(self: ControlFlowGraph, name: int): BasicBlock =
  while name >= self.basicBlocks.len:
    self.basicBlocks.add(nil)
  let existing = self.basicBlocks[name]
  if not existing.isNil:
    return existing
  let node = BasicBlock(name: name)
  self.basicBlocks[name] = node
  self.numCreated += 1
  if self.numCreated == 1:
    self.startBasicBlock = node
  return node

proc addEdge(self: ControlFlowGraph, edge: BasicBlockEdge) =
  self.edgeList.add(edge)

proc numNodes(self: ControlFlowGraph): int = self.numCreated

proc newBasicBlockEdge(cfg: ControlFlowGraph, fromName: int, toName: int): BasicBlockEdge =
  let e = BasicBlockEdge(
    fromBb: cfg.createNode(fromName),
    toBb: cfg.createNode(toName),
  )
  e.fromBb.addOutEdge(e.toBb)
  e.toBb.addInEdge(e.fromBb)
  cfg.addEdge(e)
  return e

proc size(self: IntSet): int = self.items.len

proc contains(self: IntSet, val: int): bool =
  for i in 0 ..< self.items.len:
    if self.items[i] == val:
      return true
  return false

proc add(self: IntSet, val: int) =
  if not self.contains(val):
    self.items.add(val)

proc addNode(self: SimpleLoop, bb: BasicBlock) =
  for i in 0 ..< self.basicBlocks.len:
    if self.basicBlocks[i] == bb:
      return
  self.basicBlocks.add(bb)

proc addChildLoop(self: SimpleLoop, child: SimpleLoop) =
  for i in 0 ..< self.children.len:
    if self.children[i] == child:
      return
  self.children.add(child)

proc setParent(self: SimpleLoop, parent: SimpleLoop) =
  self.parent = parent
  parent.addChildLoop(self)

proc setNestingLevel(self: SimpleLoop, level: int) =
  self.nestingLevel = level
  if level == 0:
    self.isRoot = true

proc newSimpleLoop(bb: BasicBlock, isReducible: bool): SimpleLoop =
  let sl = SimpleLoop(isReducible: isReducible, header: bb)
  if not bb.isNil:
    sl.addNode(bb)
  return sl

proc newLoopStructureGraph(): LoopStructureGraph =
  let g = LoopStructureGraph(loopCounter: 0)
  g.root = newSimpleLoop(nil, true)
  g.root.setNestingLevel(0)
  g.root.counter = g.loopCounter
  g.loopCounter += 1
  g.loops.add(g.root)
  return g

proc createNewLoop(self: LoopStructureGraph, bb: BasicBlock, isReducible: bool): SimpleLoop =
  let lp = newSimpleLoop(bb, isReducible)
  lp.counter = self.loopCounter
  self.loopCounter += 1
  self.loops.add(lp)
  return lp

proc calcRec(self: LoopStructureGraph, lp: SimpleLoop, depth: int) =
  lp.depthLevel = depth
  for i in 0 ..< lp.children.len:
    let child = lp.children[i]
    self.calcRec(child, depth + 1)
    let cand = 1 + child.nestingLevel
    if cand > lp.nestingLevel:
      lp.setNestingLevel(cand)

proc calculateNestingLevel(self: LoopStructureGraph) =
  for i in 0 ..< self.loops.len:
    let item = self.loops[i]
    if not item.isRoot and item.parent.isNil:
      item.setParent(self.root)
  self.calcRec(self.root, 0)

proc numLoops(self: LoopStructureGraph): int = self.loops.len

proc initNode(self: UnionFindNode, bb: BasicBlock, dfsNum: int) =
  self.parent = self
  self.bb = bb
  self.dfsNumber = dfsNum
  self.loop = nil

proc findSet(self: UnionFindNode): UnionFindNode =
  var nodeList: seq[UnionFindNode] = @[]
  var node = self
  while true:
    let p = node.parent
    if p.isNil or p == node:
      break
    let gp = p.parent
    if not gp.isNil and p != gp:
      nodeList.add(node)
    node = p
  for i in 0 ..< nodeList.len:
    nodeList[i].parent = node
  return node

proc newIdentityDict(): IdentityDict =
  IdentityDict(buckets: newSeq[IdDictEntry](16), size: 0)

proc hashBb(key: BasicBlock): int =
  let h = key.name
  return h xor (h shr 16)

proc at(self: IdentityDict, key: BasicBlock): int64 =
  let h = hashBb(key)
  let idx = (self.buckets.len - 1) and h
  var cur = self.buckets[idx]
  while not cur.isNil:
    if cur.hash == h and cur.key == key:
      return cur.val
    cur = cur.next
  return Unvisited

proc resize(self: IdentityDict) =
  let old = self.buckets
  let oldLen = old.len
  var fresh = newSeq[IdDictEntry](oldLen * 2)
  let mask = oldLen * 2 - 1
  for i in 0 ..< oldLen:
    var cur = old[i]
    while not cur.isNil:
      let nxt = cur.next
      let dst = cur.hash and mask
      cur.next = fresh[dst]
      fresh[dst] = cur
      cur = nxt
  self.buckets = fresh

proc atPut(self: IdentityDict, key: BasicBlock, val: int64) =
  let h = hashBb(key)
  let idx = (self.buckets.len - 1) and h
  var cur = self.buckets[idx]
  if cur.isNil:
    self.buckets[idx] = IdDictEntry(hash: h, key: key, val: val, next: nil)
    self.size += 1
  else:
    while not cur.isNil:
      if cur.hash == h and cur.key == key:
        cur.val = val
        return
      let nxt = cur.next
      if nxt.isNil:
        cur.next = IdDictEntry(hash: h, key: key, val: val, next: nil)
        self.size += 1
        break
      cur = nxt
  if self.size > self.buckets.len:
    self.resize()

proc isAncestor(self: HavlakLoopFinder, w: int, v: int): bool =
  return w <= v and v <= self.last[w]

proc doDfs(self: HavlakLoopFinder, currentNode: BasicBlock, current: int): int =
  self.nodes[current].initNode(currentNode, current)
  self.number.atPut(currentNode, current.int64)
  var lastId = current
  for i in 0 ..< currentNode.outEdges.len:
    let target = currentNode.outEdges[i]
    if self.number.at(target) == Unvisited:
      lastId = self.doDfs(target, lastId + 1)
  self.last[current] = lastId
  return lastId

proc findLoops(self: HavlakLoopFinder) =
  let start = self.cfg.startBasicBlock
  if start.isNil:
    return
  let sz = self.cfg.numNodes()
  self.nonBackPreds = newSeq[IntSet](sz)
  self.backPreds = newSeq[seq[int]](sz)
  self.number = newIdentityDict()
  self.nodes = newSeq[UnionFindNode](sz)
  self.header = newSeq[int](sz)
  self.bbType = newSeq[BasicBlockClass](sz)
  self.last = newSeq[int](sz)
  for i in 0 ..< sz:
    self.nonBackPreds[i] = IntSet(items: @[])
    self.backPreds[i] = @[]
    self.nodes[i] = UnionFindNode()
  for i in 0 ..< self.cfg.basicBlocks.len:
    let bb = self.cfg.basicBlocks[i]
    if not bb.isNil:
      self.number.atPut(bb, Unvisited)
  discard self.doDfs(start, 0)

  for w in 0 ..< sz:
    self.header[w] = 0
    self.bbType[w] = bbcNonHeader
    let nodeW = self.nodes[w].bb
    if nodeW.isNil:
      self.bbType[w] = bbcDead
    elif nodeW.getNumPred() > 0:
      for j in 0 ..< nodeW.inEdges.len:
        let v = self.number.at(nodeW.inEdges[j])
        if v != Unvisited:
          if self.isAncestor(w, v.int):
            self.backPreds[w].add(v.int)
          else:
            self.nonBackPreds[w].add(v.int)

  var w = sz - 1
  while w >= 0:
    var nodePool: seq[UnionFindNode] = @[]
    let nodeW = self.nodes[w].bb
    if not nodeW.isNil:
      let bp = self.backPreds[w]
      for i in 0 ..< bp.len:
        let v = bp[i]
        if v != w:
          nodePool.add(self.nodes[v].findSet())
        else:
          self.bbType[w] = bbcSelfLoop
      var workList: seq[UnionFindNode] = @[]
      for i in 0 ..< nodePool.len:
        workList.add(nodePool[i])
      if nodePool.len != 0:
        self.bbType[w] = bbcReducible
      var head = 0
      while head < workList.len:
        let x = workList[head]
        head += 1
        let nbp = self.nonBackPreds[x.dfsNumber]
        if nbp.size() > MaxNonBackPreds:
          return
        for i in 0 ..< nbp.items.len:
          let ydash = self.nodes[nbp.items[i]].findSet()
          if not self.isAncestor(w, ydash.dfsNumber):
            self.bbType[w] = bbcIrreducible
            self.nonBackPreds[w].add(ydash.dfsNumber)
          elif ydash.dfsNumber != w:
            var found = false
            for k in 0 ..< nodePool.len:
              if nodePool[k] == ydash:
                found = true
                break
            if not found:
              workList.add(ydash)
              nodePool.add(ydash)
    let isSelf = self.bbType[w] == bbcSelfLoop
    if nodePool.len > 0 or isSelf:
      let isRed = self.bbType[w] != bbcIrreducible
      let lp = self.lsg.createNewLoop(nodeW, isRed)
      self.nodes[w].loop = lp
      for i in 0 ..< nodePool.len:
        let node = nodePool[i]
        self.header[node.dfsNumber] = w
        node.parent = self.nodes[w]
        let nl = node.loop
        if not nl.isNil:
          nl.setParent(lp)
        else:
          let nbb = node.bb
          if not nbb.isNil:
            lp.addNode(nbb)
    w -= 1

proc newLoopTesterApp(): LoopTesterApp =
  let app = LoopTesterApp(
    cfg: ControlFlowGraph(),
    lsg: newLoopStructureGraph(),
  )
  discard app.cfg.createNode(0)
  return app

proc buildDiamond(self: LoopTesterApp, start: int): int =
  discard newBasicBlockEdge(self.cfg, start, start + 1)
  discard newBasicBlockEdge(self.cfg, start, start + 2)
  discard newBasicBlockEdge(self.cfg, start + 1, start + 3)
  discard newBasicBlockEdge(self.cfg, start + 2, start + 3)
  return start + 3

proc buildConnect(self: LoopTesterApp, start: int, stop: int) =
  discard newBasicBlockEdge(self.cfg, start, stop)

proc buildStraight(self: LoopTesterApp, start: int, n: int): int =
  for i in 0 ..< n:
    self.buildConnect(start + i, start + i + 1)
  return start + n

proc buildBaseLoop(self: LoopTesterApp, fromBb: int): int =
  let header = self.buildStraight(fromBb, 1)
  let d1 = self.buildDiamond(header)
  let d11 = self.buildStraight(d1, 1)
  let d2 = self.buildDiamond(d11)
  let footer = self.buildStraight(d2, 1)
  self.buildConnect(d2, d11)
  self.buildConnect(d1, header)
  self.buildConnect(footer, fromBb)
  return self.buildStraight(footer, 1)

proc runApp(self: LoopTesterApp, dummy: int, findIters: int, par: int, ppar: int, pppar: int): (int, int) =
  discard self.cfg.createNode(0)
  discard self.buildBaseLoop(0)
  discard self.cfg.createNode(1)
  discard newBasicBlockEdge(self.cfg, 0, 2)
  for i in 0 ..< dummy:
    HavlakLoopFinder(cfg: self.cfg, lsg: self.lsg, number: newIdentityDict()).findLoops()
  var n = 2
  for p in 0 ..< par:
    discard self.cfg.createNode(n + 1)
    self.buildConnect(2, n + 1)
    n += 1
    for pp in 0 ..< ppar:
      let top = n
      n = self.buildStraight(n, 1)
      for ppp in 0 ..< pppar:
        n = self.buildBaseLoop(n)
      let bottom = self.buildStraight(n, 1)
      self.buildConnect(n, top)
      n = bottom
    self.buildConnect(n, 1)
  HavlakLoopFinder(cfg: self.cfg, lsg: self.lsg, number: newIdentityDict()).findLoops()
  for i in 0 ..< findIters:
    HavlakLoopFinder(cfg: self.cfg, lsg: newLoopStructureGraph(), number: newIdentityDict()).findLoops()
  self.lsg.calculateNestingLevel()
  return (self.lsg.numLoops(), self.cfg.numNodes())

proc innerBenchmarkLoop(innerIterations: int): int64 =
  let (loops, nodes) = newLoopTesterApp().runApp(innerIterations, 50, 10, 10, 5)
  let ok =
    (innerIterations == 15000 and loops == 46602 and nodes == 5213) or
    (innerIterations == 1500 and loops == 6102 and nodes == 5213) or
    (innerIterations == 150 and loops == 2052 and nodes == 5213) or
    (innerIterations == 15 and loops == 1647 and nodes == 5213) or
    (innerIterations == 1 and loops == 1605 and nodes == 5213)
  if not ok:
    quit("Checksum mismatch in Havlak: loops=" & $loops & " nodes=" & $nodes, 1)
  return (loops.int64 * 100000'i64) + nodes.int64

proc main() =
  let samples = argOrDefault(1, 5)
  let warmup = argOrDefault(2, 1)
  let batch = argOrDefault(3, 1)
  let innerParam = argOrDefault(4, 1)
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
