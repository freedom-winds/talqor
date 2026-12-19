package main

import (
	"fmt"
	"os"

	"awfy/internal/harness"
)

const (
	initialVectorSize = 10
	unvisited         = 2147483647
	maxNonBackPreds   = 32 * 1024
)

type somVector[T any] struct {
	storage  []T
	firstIdx int32
	lastIdx  int32
}

func newSomVector[T any](size int32) somVector[T] {
	if size > 0 {
		return somVector[T]{storage: make([]T, size)}
	}
	return somVector[T]{}
}

func (v *somVector[T]) at(idx int32) T {
	var zero T
	if idx < 0 || int(idx) >= len(v.storage) {
		return zero
	}
	return v.storage[idx]
}

func (v *somVector[T]) atPut(idx int32, val T) {
	if len(v.storage) == 0 {
		n := idx + 1
		if n < initialVectorSize {
			n = initialVectorSize
		}
		v.storage = make([]T, n)
	} else if int(idx) >= len(v.storage) {
		newLen := len(v.storage)
		for newLen <= int(idx) {
			newLen *= 2
		}
		grown := make([]T, newLen)
		copy(grown, v.storage)
		v.storage = grown
	}
	v.storage[idx] = val
	if v.lastIdx < idx+1 {
		v.lastIdx = idx + 1
	}
}

func (v *somVector[T]) append(elem T) {
	if len(v.storage) == 0 {
		v.storage = make([]T, initialVectorSize)
	} else if int(v.lastIdx) >= len(v.storage) {
		grown := make([]T, len(v.storage)*2)
		copy(grown, v.storage)
		v.storage = grown
	}
	v.storage[v.lastIdx] = elem
	v.lastIdx++
}

func (v *somVector[T]) isEmpty() bool { return v.lastIdx == v.firstIdx }
func (v *somVector[T]) size() int32   { return v.lastIdx - v.firstIdx }

func (v *somVector[T]) removeFirst() T {
	var zero T
	if v.isEmpty() {
		return zero
	}
	v.firstIdx++
	return v.storage[v.firstIdx-1]
}

func (v *somVector[T]) removeAll() {
	var zero T
	v.firstIdx = 0
	v.lastIdx = 0
	for i := range v.storage {
		v.storage[i] = zero
	}
}

func (v *somVector[T]) forEach(fn func(T)) {
	for i := v.firstIdx; i < v.lastIdx; i++ {
		fn(v.storage[i])
	}
}

func (v *somVector[T]) hasSome(pred func(T) bool) bool {
	for i := v.firstIdx; i < v.lastIdx; i++ {
		if pred(v.storage[i]) {
			return true
		}
	}
	return false
}

type somIntSet struct {
	items somVector[int32]
}

func newSomIntSet() *somIntSet {
	return &somIntSet{items: newSomVector[int32](initialVectorSize)}
}

func (s *somIntSet) size() int32 { return s.items.size() }

func (s *somIntSet) contains(val int32) bool {
	return s.items.hasSome(func(it int32) bool { return it == val })
}

func (s *somIntSet) add(val int32) {
	if !s.contains(val) {
		s.items.append(val)
	}
}

func (s *somIntSet) forEach(fn func(int32)) {
	s.items.forEach(fn)
}

type somIdentitySet[T any] struct {
	items somVector[*T]
}

func newSomIdentitySet[T any](size int32) somIdentitySet[T] {
	return somIdentitySet[T]{items: newSomVector[*T](size)}
}

func (s *somIdentitySet[T]) contains(obj *T) bool {
	return s.items.hasSome(func(it *T) bool { return it == obj })
}

func (s *somIdentitySet[T]) add(obj *T) {
	if !s.contains(obj) {
		s.items.append(obj)
	}
}

func (s *somIdentitySet[T]) forEach(fn func(*T)) {
	s.items.forEach(fn)
}

type dictEntry struct {
	hash  int32
	key   *basicBlock
	value int32
	next  *dictEntry
}

type somIdentityDict struct {
	buckets []*dictEntry
	size    int32
}

func newSomIdentityDict(capacity int) somIdentityDict {
	return somIdentityDict{buckets: make([]*dictEntry, capacity)}
}

func computeHash(key *basicBlock) int32 {
	if key == nil {
		return 0
	}
	h := uint32(key.customHash())
	return int32(h ^ (h >> 16))
}

func (d *somIdentityDict) bucketIdx(hash int32) int {
	return int(int32(len(d.buckets)-1) & hash)
}

func (d *somIdentityDict) resize() {
	oldLen := len(d.buckets)
	oldBuckets := d.buckets
	d.buckets = make([]*dictEntry, oldLen*2)
	newMask := int32(len(d.buckets)) - 1
	for i := 0; i < oldLen; i++ {
		current := oldBuckets[i]
		if current == nil {
			continue
		}
		if current.next == nil {
			d.buckets[int(current.hash&newMask)] = current
		} else {
			var loHead, loTail, hiHead, hiTail *dictEntry
			for current != nil {
				if (current.hash & int32(oldLen)) == 0 {
					if loTail == nil {
						loHead = current
					} else {
						loTail.next = current
					}
					loTail = current
				} else {
					if hiTail == nil {
						hiHead = current
					} else {
						hiTail.next = current
					}
					hiTail = current
				}
				current = current.next
			}
			if loTail != nil {
				loTail.next = nil
				d.buckets[i] = loHead
			}
			if hiTail != nil {
				hiTail.next = nil
				d.buckets[i+oldLen] = hiHead
			}
		}
	}
}

func (d *somIdentityDict) at(key *basicBlock) int32 {
	hash := computeHash(key)
	e := d.buckets[d.bucketIdx(hash)]
	for e != nil {
		if e.hash == hash && e.key == key {
			return e.value
		}
		e = e.next
	}
	return 0
}

func (d *somIdentityDict) atPut(key *basicBlock, value int32) {
	hash := computeHash(key)
	idx := d.bucketIdx(hash)
	current := d.buckets[idx]
	if current == nil {
		d.buckets[idx] = &dictEntry{hash: hash, key: key, value: value}
		d.size++
	} else {
		for {
			if current.hash == hash && current.key == key {
				current.value = value
				return
			}
			if current.next == nil {
				d.size++
				current.next = &dictEntry{hash: hash, key: key, value: value}
				break
			}
			current = current.next
		}
	}
	if int(d.size) > len(d.buckets) {
		d.resize()
	}
}

func (d *somIdentityDict) removeAll() {
	for i := range d.buckets {
		d.buckets[i] = nil
	}
	d.size = 0
}

type basicBlockClass int32

const (
	bbTop basicBlockClass = iota
	bbNonHeader
	bbReducible
	bbSelf
	bbIrreducible
	bbDead
	bbLast
)

type basicBlock struct {
	name     int32
	inEdges  somVector[*basicBlock]
	outEdges somVector[*basicBlock]
}

func newBasicBlock(name int32) *basicBlock {
	return &basicBlock{
		name:     name,
		inEdges:  newSomVector[*basicBlock](2),
		outEdges: newSomVector[*basicBlock](2),
	}
}

func (b *basicBlock) getNumPred() int32          { return b.inEdges.size() }
func (b *basicBlock) addOutEdge(to *basicBlock)  { b.outEdges.append(to) }
func (b *basicBlock) addInEdge(from *basicBlock) { b.inEdges.append(from) }
func (b *basicBlock) customHash() int32          { return b.name }

type basicBlockEdge struct {
	from *basicBlock
	to   *basicBlock
}

func newBasicBlockEdge(from, to *basicBlock) *basicBlockEdge {
	from.addOutEdge(to)
	to.addInEdge(from)
	return &basicBlockEdge{from: from, to: to}
}

type controlFlowGraph struct {
	startBasicBlock *basicBlock
	basicBlocks     somVector[*basicBlock]
	edgeList        somVector[*basicBlockEdge]
}

func (g *controlFlowGraph) createNode(name int32) *basicBlock {
	node := g.basicBlocks.at(name)
	if node == nil {
		node = newBasicBlock(name)
		g.basicBlocks.atPut(name, node)
	}
	if g.numNodes() == 1 {
		g.startBasicBlock = node
	}
	return node
}

func (g *controlFlowGraph) addEdge(fromName, toName int32) {
	from := g.createNode(fromName)
	to := g.createNode(toName)
	g.edgeList.append(newBasicBlockEdge(from, to))
}

func (g *controlFlowGraph) numNodes() int32 { return g.basicBlocks.size() }

type simpleLoop struct {
	isReducible  bool
	parent       *simpleLoop
	isRoot       bool
	nestingLevel int32
	depthLevel   int32
	counter      int32
	basicBlocks  somIdentitySet[basicBlock]
	children     somIdentitySet[simpleLoop]
	header       *basicBlock
}

func newSimpleLoop(bb *basicBlock, reducible bool) *simpleLoop {
	l := &simpleLoop{
		isReducible: reducible,
		basicBlocks: newSomIdentitySet[basicBlock](initialVectorSize),
		children:    newSomIdentitySet[simpleLoop](initialVectorSize),
		header:      bb,
	}
	if bb != nil {
		l.basicBlocks.add(bb)
	}
	return l
}

func (l *simpleLoop) addNode(bb *basicBlock)        { l.basicBlocks.add(bb) }
func (l *simpleLoop) addChildLoop(child *simpleLoop) { l.children.add(child) }

func (l *simpleLoop) setParent(p *simpleLoop) {
	l.parent = p
	p.addChildLoop(l)
}

func (l *simpleLoop) setNestingLevel(level int32) {
	l.nestingLevel = level
	if level == 0 {
		l.isRoot = true
	}
}

type loopStructureGraph struct {
	loopCounter int32
	loops       somVector[*simpleLoop]
	root        *simpleLoop
}

func newLoopStructureGraph() *loopStructureGraph {
	lsg := &loopStructureGraph{}
	root := newSimpleLoop(nil, true)
	root.setNestingLevel(0)
	root.counter = lsg.loopCounter
	lsg.loopCounter++
	lsg.root = root
	lsg.loops.append(root)
	return lsg
}

func (lsg *loopStructureGraph) createNewLoop(bb *basicBlock, isReducible bool) *simpleLoop {
	l := newSimpleLoop(bb, isReducible)
	l.counter = lsg.loopCounter
	lsg.loopCounter++
	lsg.loops.append(l)
	return l
}

func (lsg *loopStructureGraph) calculateNestingLevelRec(loop *simpleLoop, depth int32) {
	loop.depthLevel = depth
	loop.children.forEach(func(child *simpleLoop) {
		lsg.calculateNestingLevelRec(child, depth+1)
		cand := 1 + child.nestingLevel
		if cand > loop.nestingLevel {
			loop.setNestingLevel(cand)
		} else {
			loop.setNestingLevel(loop.nestingLevel)
		}
	})
}

func (lsg *loopStructureGraph) calculateNestingLevel() {
	lsg.loops.forEach(func(loop *simpleLoop) {
		if !loop.isRoot && loop.parent == nil {
			loop.setParent(lsg.root)
		}
	})
	lsg.calculateNestingLevelRec(lsg.root, 0)
}

func (lsg *loopStructureGraph) numLoops() int32 { return lsg.loops.size() }

type unionFindNode struct {
	parent    *unionFindNode
	bb        *basicBlock
	dfsNumber int32
	loop      *simpleLoop
}

func (n *unionFindNode) initNode(block *basicBlock, dfsNum int32) {
	n.parent = n
	n.bb = block
	n.dfsNumber = dfsNum
	n.loop = nil
}

func (n *unionFindNode) findSet() *unionFindNode {
	var nodeList somVector[*unionFindNode]
	node := n
	for node != node.parent {
		if node.parent != node.parent.parent {
			nodeList.append(node)
		}
		node = node.parent
	}
	nodeList.forEach(func(item *unionFindNode) { item.unionWith(node) })
	return node
}

func (n *unionFindNode) unionWith(other *unionFindNode) {
	n.parent = other
}

type havlakLoopFinder struct {
	cfg          *controlFlowGraph
	lsg          *loopStructureGraph
	nonBackPreds somVector[*somIntSet]
	backPreds    somVector[*somVector[int32]]
	number       somIdentityDict
	maxSize      int32
	header       []int32
	bbType       []basicBlockClass
	last         []int32
	nodes        []*unionFindNode
}

func newHavlakLoopFinder(cfg *controlFlowGraph, lsg *loopStructureGraph) *havlakLoopFinder {
	return &havlakLoopFinder{
		cfg:    cfg,
		lsg:    lsg,
		number: newSomIdentityDict(16),
	}
}

func (f *havlakLoopFinder) isAncestor(w, v int32) bool {
	return w <= v && v <= f.last[w]
}

func (f *havlakLoopFinder) doDFS(currentNode *basicBlock, current int32) int32 {
	f.nodes[current].initNode(currentNode, current)
	f.number.atPut(currentNode, current)
	lastID := current
	currentNode.outEdges.forEach(func(target *basicBlock) {
		if f.number.at(target) == unvisited {
			lastID = f.doDFS(target, lastID+1)
		}
	})
	f.last[current] = lastID
	return lastID
}

func (f *havlakLoopFinder) initAllNodes() {
	f.cfg.basicBlocks.forEach(func(bb *basicBlock) {
		f.number.atPut(bb, unvisited)
	})
	f.doDFS(f.cfg.startBasicBlock, 0)
}

func (f *havlakLoopFinder) processEdges(nodeW *basicBlock, w int32) {
	if nodeW.getNumPred() <= 0 {
		return
	}
	nodeW.inEdges.forEach(func(nodeV *basicBlock) {
		v := f.number.at(nodeV)
		if v != unvisited {
			if f.isAncestor(w, v) {
				f.backPreds.at(w).append(v)
			} else {
				f.nonBackPreds.at(w).add(v)
			}
		}
	})
}

func (f *havlakLoopFinder) identifyEdges(size int32) {
	for w := int32(0); w < size; w++ {
		f.header[w] = 0
		f.bbType[w] = bbNonHeader
		nodeW := f.nodes[w].bb
		if nodeW == nil {
			f.bbType[w] = bbDead
		} else {
			f.processEdges(nodeW, w)
		}
	}
}

func (f *havlakLoopFinder) stepD(w int32, nodePool *somVector[*unionFindNode]) {
	f.backPreds.at(w).forEach(func(v int32) {
		if v != w {
			nodePool.append(f.nodes[v].findSet())
		} else {
			f.bbType[w] = bbSelf
		}
	})
}

func (f *havlakLoopFinder) stepEProcessNonBackPreds(
	w int32,
	nodePool *somVector[*unionFindNode],
	workList *somVector[*unionFindNode],
	x *unionFindNode,
) {
	f.nonBackPreds.at(x.dfsNumber).forEach(func(i int32) {
		y := f.nodes[i]
		ydash := y.findSet()
		if !f.isAncestor(w, ydash.dfsNumber) {
			f.bbType[w] = bbIrreducible
			f.nonBackPreds.at(w).add(ydash.dfsNumber)
		} else if ydash.dfsNumber != w {
			if !nodePool.hasSome(func(e *unionFindNode) bool { return e == ydash }) {
				workList.append(ydash)
				nodePool.append(ydash)
			}
		}
	})
}

func (f *havlakLoopFinder) setLoopAttributes(w int32, nodePool *somVector[*unionFindNode], loop *simpleLoop) {
	f.nodes[w].loop = loop
	nodePool.forEach(func(node *unionFindNode) {
		f.header[node.dfsNumber] = w
		node.unionWith(f.nodes[w])
		if node.loop != nil {
			node.loop.setParent(loop)
		} else {
			loop.addNode(node.bb)
		}
	})
}

func (f *havlakLoopFinder) findLoops() {
	if f.cfg.startBasicBlock == nil {
		return
	}
	size := f.cfg.numNodes()
	f.nonBackPreds.removeAll()
	f.backPreds.removeAll()
	f.number.removeAll()

	if size > f.maxSize {
		f.header = make([]int32, size)
		f.bbType = make([]basicBlockClass, size)
		f.last = make([]int32, size)
		f.nodes = make([]*unionFindNode, size)
		f.maxSize = size
	}

	for i := int32(0); i < size; i++ {
		f.nonBackPreds.append(newSomIntSet())
		bp := newSomVector[int32](0)
		f.backPreds.append(&bp)
		f.nodes[i] = &unionFindNode{}
	}

	f.initAllNodes()
	f.identifyEdges(size)
	f.header[0] = 0

	for w := size - 1; w >= 0; w-- {
		var nodePool somVector[*unionFindNode]
		nodeW := f.nodes[w].bb
		if nodeW != nil {
			f.stepD(w, &nodePool)
			var workList somVector[*unionFindNode]
			nodePool.forEach(func(n *unionFindNode) { workList.append(n) })
			if nodePool.size() != 0 {
				f.bbType[w] = bbReducible
			}
			for !workList.isEmpty() {
				x := workList.removeFirst()
				if f.nonBackPreds.at(x.dfsNumber).size() > maxNonBackPreds {
					return
				}
				f.stepEProcessNonBackPreds(w, &nodePool, &workList, x)
			}
		}
		if nodePool.size() > 0 || f.bbType[w] == bbSelf {
			loop := f.lsg.createNewLoop(nodeW, f.bbType[w] != bbIrreducible)
			f.setLoopAttributes(w, &nodePool, loop)
		}
	}
}

type loopResult struct {
	numLoops int32
	numNodes int32
}

type loopTesterApp struct {
	cfg controlFlowGraph
	lsg *loopStructureGraph
}

func newLoopTesterApp() *loopTesterApp {
	app := &loopTesterApp{lsg: newLoopStructureGraph()}
	app.cfg.createNode(0)
	return app
}

func (a *loopTesterApp) buildDiamond(start int32) int32 {
	a.cfg.addEdge(start, start+1)
	a.cfg.addEdge(start, start+2)
	a.cfg.addEdge(start+1, start+3)
	a.cfg.addEdge(start+2, start+3)
	return start + 3
}

func (a *loopTesterApp) buildConnect(start, end int32) {
	a.cfg.addEdge(start, end)
}

func (a *loopTesterApp) buildStraight(start, n int32) int32 {
	for i := int32(0); i < n; i++ {
		a.buildConnect(start+i, start+i+1)
	}
	return start + n
}

func (a *loopTesterApp) buildBaseLoop(from int32) int32 {
	header := a.buildStraight(from, 1)
	diamond1 := a.buildDiamond(header)
	d11 := a.buildStraight(diamond1, 1)
	diamond2 := a.buildDiamond(d11)
	footer := a.buildStraight(diamond2, 1)
	a.buildConnect(diamond2, d11)
	a.buildConnect(diamond1, header)
	a.buildConnect(footer, from)
	footer = a.buildStraight(footer, 1)
	return footer
}

func (a *loopTesterApp) constructSimpleCFG() {
	a.cfg.createNode(0)
	a.buildBaseLoop(0)
	a.cfg.createNode(1)
	a.cfg.addEdge(0, 2)
}

func (a *loopTesterApp) constructCFG(parLoops, pparLoops, ppparLoops int32) {
	n := int32(2)
	for p := int32(0); p < parLoops; p++ {
		a.cfg.createNode(n + 1)
		a.buildConnect(2, n+1)
		n++
		for pp := int32(0); pp < pparLoops; pp++ {
			top := n
			n = a.buildStraight(n, 1)
			for ppp := int32(0); ppp < ppparLoops; ppp++ {
				n = a.buildBaseLoop(n)
			}
			bottom := a.buildStraight(n, 1)
			a.buildConnect(n, top)
			n = bottom
		}
		a.buildConnect(n, 1)
	}
}

func (a *loopTesterApp) findLoops(loopStructure *loopStructureGraph) {
	finder := newHavlakLoopFinder(&a.cfg, loopStructure)
	finder.findLoops()
}

func (a *loopTesterApp) addDummyLoops(numDummyLoops int32) {
	for i := int32(0); i < numDummyLoops; i++ {
		a.findLoops(a.lsg)
	}
}

func (a *loopTesterApp) run(numDummyLoops, findLoopIterations, parLoops, pparLoops, ppparLoops int32) loopResult {
	a.constructSimpleCFG()
	a.addDummyLoops(numDummyLoops)
	a.constructCFG(parLoops, pparLoops, ppparLoops)
	a.findLoops(a.lsg)
	for i := int32(0); i < findLoopIterations; i++ {
		scratch := newLoopStructureGraph()
		a.findLoops(scratch)
	}
	a.lsg.calculateNestingLevel()
	return loopResult{numLoops: a.lsg.numLoops(), numNodes: a.cfg.numNodes()}
}

type havlakBench struct{}

func (h *havlakBench) InnerBenchmarkLoop(innerIterations int32) bool {
	app := newLoopTesterApp()
	res := app.run(innerIterations, 50, 10, 10, 5)
	return verifyCounts(res, innerIterations)
}

func verifyCounts(res loopResult, innerIterations int32) bool {
	switch innerIterations {
	case 15000:
		return res.numLoops == 46602 && res.numNodes == 5213
	case 1500:
		return res.numLoops == 6102 && res.numNodes == 5213
	case 150:
		return res.numLoops == 2052 && res.numNodes == 5213
	case 15:
		return res.numLoops == 1647 && res.numNodes == 5213
	case 1:
		return res.numLoops == 1605 && res.numNodes == 5213
	default:
		fmt.Fprintf(os.Stderr, "No verification result for %d found; got %d, %d\n", innerIterations, res.numLoops, res.numNodes)
		return false
	}
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Havlak", &havlakBench{}, os.Args, 9, 1, 5, 1))
}
