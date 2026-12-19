package main

import (
	"os"
	"sort"

	"awfy/internal/harness"
)

type somVector[T comparable] struct {
	storage  []T
	firstIdx int32
	lastIdx  int32
}

func newSomVector[T comparable](size int32) somVector[T] {
	if size > 0 {
		return somVector[T]{storage: make([]T, size)}
	}
	return somVector[T]{}
}

func somVectorWith[T comparable](elem T) somVector[T] {
	v := newSomVector[T](1)
	v.append(elem)
	return v
}

func (v *somVector[T]) at(idx int32) T {
	var zero T
	if idx < 0 || int(idx) >= len(v.storage) {
		return zero
	}
	return v.storage[idx]
}

func (v *somVector[T]) append(elem T) {
	if len(v.storage) == 0 {
		v.storage = make([]T, 10)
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

func (v *somVector[T]) remove(obj T) bool {
	if v.isEmpty() {
		return false
	}
	next := make([]T, len(v.storage))
	var newLast int32
	found := false
	for i := v.firstIdx; i < v.lastIdx; i++ {
		it := v.storage[i]
		if it == obj {
			found = true
		} else {
			next[newLast] = it
			newLast++
		}
	}
	v.storage = next
	v.firstIdx = 0
	v.lastIdx = newLast
	return found
}

func (v *somVector[T]) forEach(fn func(T)) {
	for i := v.firstIdx; i < v.lastIdx; i++ {
		fn(v.storage[i])
	}
}

func (v *somVector[T]) sortBy(less func(a, b T) bool) {
	sub := v.storage[v.firstIdx:v.lastIdx]
	sort.Slice(sub, func(i, j int) bool {
		return less(sub[i], sub[j])
	})
}

type sym int32

const (
	symAbsoluteStrongest sym = iota
	symRequired
	symStrongPreferred
	symPreferred
	symStrongDefault
	symDefault
	symWeakDefault
	symAbsoluteWeakest
)

type strength struct {
	symbolicValue   sym
	arithmeticValue int32
}

var strengthTable = [8]strength{
	{symAbsoluteStrongest, -10000},
	{symRequired, -800},
	{symStrongPreferred, -600},
	{symPreferred, -400},
	{symStrongDefault, -200},
	{symDefault, 0},
	{symWeakDefault, 500},
	{symAbsoluteWeakest, 10000},
}

func strengthOf(s sym) *strength { return &strengthTable[s] }

func (s *strength) sameAs(other *strength) bool   { return s.arithmeticValue == other.arithmeticValue }
func (s *strength) stronger(other *strength) bool { return s.arithmeticValue < other.arithmeticValue }
func (s *strength) weaker(other *strength) bool   { return s.arithmeticValue > other.arithmeticValue }

func (s *strength) strongest(other *strength) *strength {
	if other.stronger(s) {
		return other
	}
	return s
}

func (s *strength) weakest(other *strength) *strength {
	if other.weaker(s) {
		return other
	}
	return s
}

type direction int32

const (
	dirNone direction = iota
	dirForward
	dirBackward
)

type variable struct {
	value        int32
	constraints  somVector[constraint]
	determinedBy constraint
	mark         int32
	walkStrength *strength
	stay         bool
}

func newVariable(val int32) *variable {
	return &variable{
		value:        val,
		constraints:  newSomVector[constraint](2),
		walkStrength: strengthOf(symAbsoluteWeakest),
		stay:         true,
	}
}

func (v *variable) addConstraint(c constraint) {
	v.constraints.append(c)
}

func (v *variable) removeConstraint(c constraint) {
	v.constraints.remove(c)
	if v.determinedBy == c {
		v.determinedBy = nil
	}
}

type constraint interface {
	getStrength() *strength
	isInput() bool
	isSatisfied() bool
	addToGraph()
	removeFromGraph()
	chooseMethod(mark int32)
	execute()
	markUnsatisfied()
	getOutput() *variable
	recalculate()
	markInputs(mark int32)
	inputsKnown(mark int32) bool
}

func addConstraint(c constraint, p *planner) {
	c.addToGraph()
	p.incrementalAdd(c)
}

func destroyConstraint(c constraint, p *planner) {
	if c.isSatisfied() {
		p.incrementalRemove(c)
	}
	c.removeFromGraph()
}

func satisfyConstraint(c constraint, mark int32, p *planner) constraint {
	c.chooseMethod(mark)
	if c.isSatisfied() {
		c.markInputs(mark)
		out := c.getOutput()
		overridden := out.determinedBy
		if overridden != nil {
			overridden.markUnsatisfied()
		}
		out.determinedBy = c
		if !p.addPropagate(c, mark) {
			panic("Cycle encountered")
		}
		out.mark = mark
		return overridden
	}
	if c.getStrength().sameAs(strengthOf(symRequired)) {
		panic("Could not satisfy a required constraint")
	}
	return nil
}

type plan struct {
	items somVector[constraint]
}

func newPlan() plan {
	return plan{items: newSomVector[constraint](15)}
}

func (pl *plan) append(c constraint) { pl.items.append(c) }
func (pl *plan) execute() {
	pl.items.forEach(func(c constraint) { c.execute() })
}

type planner struct {
	currentMark int32
}

func newPlanner() *planner {
	return &planner{currentMark: 1}
}

func (p *planner) newMark() int32 {
	p.currentMark++
	return p.currentMark
}

func addConstraintsConsumingTo(v *variable, coll *somVector[constraint]) {
	det := v.determinedBy
	v.constraints.forEach(func(c constraint) {
		if c != det && c.isSatisfied() {
			coll.append(c)
		}
	})
}

func (p *planner) removePropagateFrom(out *variable) somVector[constraint] {
	var unsatisfied somVector[constraint]
	out.determinedBy = nil
	out.walkStrength = strengthOf(symAbsoluteWeakest)
	out.stay = true
	todo := somVectorWith(out)
	for !todo.isEmpty() {
		v := todo.removeFirst()
		v.constraints.forEach(func(c constraint) {
			if !c.isSatisfied() {
				unsatisfied.append(c)
			}
		})
		det := v.determinedBy
		v.constraints.forEach(func(c constraint) {
			if c != det && c.isSatisfied() {
				c.recalculate()
				todo.append(c.getOutput())
			}
		})
	}
	unsatisfied.sortBy(func(c1, c2 constraint) bool {
		return c1.getStrength().stronger(c2.getStrength())
	})
	return unsatisfied
}

func (p *planner) makePlan(sources *somVector[constraint]) plan {
	mark := p.newMark()
	pl := newPlan()
	for !sources.isEmpty() {
		c := sources.removeFirst()
		if c.getOutput().mark != mark && c.inputsKnown(mark) {
			pl.append(c)
			c.getOutput().mark = mark
			addConstraintsConsumingTo(c.getOutput(), sources)
		}
	}
	return pl
}

func (p *planner) makeVar(val int32) *variable {
	return newVariable(val)
}

func (p *planner) incrementalAdd(c constraint) {
	mark := p.newMark()
	overridden := satisfyConstraint(c, mark, p)
	for overridden != nil {
		overridden = satisfyConstraint(overridden, mark, p)
	}
}

func (p *planner) incrementalRemove(c constraint) {
	out := c.getOutput()
	c.markUnsatisfied()
	c.removeFromGraph()
	unsatisfied := p.removePropagateFrom(out)
	unsatisfied.forEach(func(u constraint) { p.incrementalAdd(u) })
}

func (p *planner) extractPlanFromConstraints(cs *somVector[constraint]) plan {
	var sources somVector[constraint]
	cs.forEach(func(c constraint) {
		if c.isInput() && c.isSatisfied() {
			sources.append(c)
		}
	})
	return p.makePlan(&sources)
}

func (p *planner) addPropagate(c constraint, mark int32) bool {
	todo := somVectorWith(c)
	for !todo.isEmpty() {
		d := todo.removeFirst()
		if d.getOutput().mark == mark {
			p.incrementalRemove(c)
			return false
		}
		d.recalculate()
		addConstraintsConsumingTo(d.getOutput(), &todo)
	}
	return true
}

func (p *planner) change(v *variable, newValue int32) {
	editC := newEditConstraint(v, symPreferred, p)
	editV := somVectorWith[constraint](editC)
	pl := p.extractPlanFromConstraints(&editV)
	for i := 0; i < 10; i++ {
		v.value = newValue
		pl.execute()
	}
	destroyConstraint(editC, p)
}

func isKnownVar(v *variable, mark int32) bool {
	return v.mark == mark || v.stay || v.determinedBy == nil
}

type binaryBase struct {
	str *strength
	v1  *variable
	v2  *variable
	dir direction
}

func (b *binaryBase) getStrength() *strength { return b.str }
func (b *binaryBase) isInput() bool          { return false }
func (b *binaryBase) isSatisfied() bool      { return b.dir != dirNone }
func (b *binaryBase) markUnsatisfied()       { b.dir = dirNone }

func (b *binaryBase) chooseMethod(mark int32) {
	if b.v1.mark == mark {
		if b.v2.mark != mark && b.str.stronger(b.v2.walkStrength) {
			b.dir = dirForward
		} else {
			b.dir = dirNone
		}
		return
	}
	if b.v2.mark == mark {
		if b.v1.mark != mark && b.str.stronger(b.v1.walkStrength) {
			b.dir = dirBackward
		} else {
			b.dir = dirNone
		}
		return
	}
	if b.v1.walkStrength.weaker(b.v2.walkStrength) {
		if b.str.stronger(b.v1.walkStrength) {
			b.dir = dirBackward
		} else {
			b.dir = dirNone
		}
		return
	}
	if b.str.stronger(b.v2.walkStrength) {
		b.dir = dirForward
	} else {
		b.dir = dirNone
	}
}

func (b *binaryBase) markInputs(mark int32) {
	if b.dir == dirForward {
		b.v1.mark = mark
	} else {
		b.v2.mark = mark
	}
}

func (b *binaryBase) inputsKnown(mark int32) bool {
	in := b.v2
	if b.dir == dirForward {
		in = b.v1
	}
	return isKnownVar(in, mark)
}

func (b *binaryBase) getOutput() *variable {
	if b.dir == dirForward {
		return b.v2
	}
	return b.v1
}

type equalityConstraint struct {
	binaryBase
}

func newEqualityConstraint(v1, v2 *variable, s sym, p *planner) *equalityConstraint {
	c := &equalityConstraint{binaryBase: binaryBase{str: strengthOf(s), v1: v1, v2: v2}}
	addConstraint(c, p)
	return c
}

func (c *equalityConstraint) addToGraph() {
	c.v1.addConstraint(c)
	c.v2.addConstraint(c)
	c.dir = dirNone
}

func (c *equalityConstraint) removeFromGraph() {
	if c.v1 != nil {
		c.v1.removeConstraint(c)
	}
	if c.v2 != nil {
		c.v2.removeConstraint(c)
	}
	c.dir = dirNone
}

func (c *equalityConstraint) execute() {
	if c.dir == dirForward {
		c.v2.value = c.v1.value
	} else {
		c.v1.value = c.v2.value
	}
}

func (c *equalityConstraint) recalculate() {
	input := c.v2
	output := c.v1
	if c.dir == dirForward {
		input = c.v1
		output = c.v2
	}
	output.walkStrength = c.str.weakest(input.walkStrength)
	output.stay = input.stay
	if output.stay {
		c.execute()
	}
}

type scaleConstraint struct {
	binaryBase
	scale  *variable
	offset *variable
}

func newScaleConstraint(src, scale, offset, dest *variable, s sym, p *planner) *scaleConstraint {
	c := &scaleConstraint{
		binaryBase: binaryBase{str: strengthOf(s), v1: src, v2: dest},
		scale:      scale,
		offset:     offset,
	}
	addConstraint(c, p)
	return c
}

func (c *scaleConstraint) addToGraph() {
	c.v1.addConstraint(c)
	c.v2.addConstraint(c)
	c.scale.addConstraint(c)
	c.offset.addConstraint(c)
	c.dir = dirNone
}

func (c *scaleConstraint) removeFromGraph() {
	if c.v1 != nil {
		c.v1.removeConstraint(c)
	}
	if c.v2 != nil {
		c.v2.removeConstraint(c)
	}
	if c.scale != nil {
		c.scale.removeConstraint(c)
	}
	if c.offset != nil {
		c.offset.removeConstraint(c)
	}
	c.dir = dirNone
}

func (c *scaleConstraint) execute() {
	if c.dir == dirForward {
		c.v2.value = c.v1.value*c.scale.value + c.offset.value
	} else {
		c.v1.value = (c.v2.value - c.offset.value) / c.scale.value
	}
}

func (c *scaleConstraint) markInputs(mark int32) {
	if c.dir == dirForward {
		c.v1.mark = mark
	} else {
		c.v2.mark = mark
	}
	c.scale.mark = mark
	c.offset.mark = mark
}

func (c *scaleConstraint) inputsKnown(mark int32) bool {
	in := c.v2
	if c.dir == dirForward {
		in = c.v1
	}
	return isKnownVar(in, mark) && isKnownVar(c.scale, mark) && isKnownVar(c.offset, mark)
}

func (c *scaleConstraint) recalculate() {
	input := c.v2
	output := c.v1
	if c.dir == dirForward {
		input = c.v1
		output = c.v2
	}
	output.walkStrength = c.str.weakest(input.walkStrength)
	output.stay = input.stay && c.scale.stay && c.offset.stay
	if output.stay {
		c.execute()
	}
}

type unaryBase struct {
	str       *strength
	output    *variable
	satisfied bool
}

func (u *unaryBase) getStrength() *strength    { return u.str }
func (u *unaryBase) isSatisfied() bool         { return u.satisfied }
func (u *unaryBase) markInputs(_ int32)        {}
func (u *unaryBase) inputsKnown(_ int32) bool  { return true }
func (u *unaryBase) markUnsatisfied()          { u.satisfied = false }
func (u *unaryBase) getOutput() *variable      { return u.output }
func (u *unaryBase) chooseMethod(mark int32) {
	u.satisfied = u.output.mark != mark && u.str.stronger(u.output.walkStrength)
}

type editConstraint struct {
	unaryBase
}

func newEditConstraint(v *variable, s sym, p *planner) *editConstraint {
	c := &editConstraint{unaryBase: unaryBase{str: strengthOf(s), output: v}}
	addConstraint(c, p)
	return c
}

func (c *editConstraint) isInput() bool { return true }
func (c *editConstraint) addToGraph() {
	c.output.addConstraint(c)
	c.satisfied = false
}
func (c *editConstraint) removeFromGraph() {
	if c.output != nil {
		c.output.removeConstraint(c)
	}
	c.satisfied = false
}
func (c *editConstraint) execute() {}
func (c *editConstraint) recalculate() {
	c.output.walkStrength = c.str
	c.output.stay = false
}

type stayConstraint struct {
	unaryBase
}

func newStayConstraint(v *variable, s sym, p *planner) *stayConstraint {
	c := &stayConstraint{unaryBase: unaryBase{str: strengthOf(s), output: v}}
	addConstraint(c, p)
	return c
}

func (c *stayConstraint) isInput() bool { return false }
func (c *stayConstraint) addToGraph() {
	c.output.addConstraint(c)
	c.satisfied = false
}
func (c *stayConstraint) removeFromGraph() {
	if c.output != nil {
		c.output.removeConstraint(c)
	}
	c.satisfied = false
}
func (c *stayConstraint) execute() {}
func (c *stayConstraint) recalculate() {
	c.output.walkStrength = c.str
	c.output.stay = true
}

func chainTest(n int32) {
	p := newPlanner()
	variables := make([]*variable, n+1)
	for i := int32(0); i <= n; i++ {
		variables[i] = p.makeVar(0)
	}
	for i := int32(0); i < n; i++ {
		newEqualityConstraint(variables[i], variables[i+1], symRequired, p)
	}
	newStayConstraint(variables[n], symStrongDefault, p)
	editC := newEditConstraint(variables[0], symPreferred, p)
	editV := somVectorWith[constraint](editC)
	pl := p.extractPlanFromConstraints(&editV)
	for i := int32(0); i < 100; i++ {
		variables[0].value = i
		pl.execute()
		if variables[n].value != i {
			panic("Chain test failed!")
		}
	}
	destroyConstraint(editC, p)
}

func projectionTest(n int32) {
	p := newPlanner()
	var dests somVector[*variable]
	scale := p.makeVar(10)
	offset := p.makeVar(1000)
	var src, dst *variable
	for i := int32(1); i <= n; i++ {
		src = p.makeVar(i)
		dst = p.makeVar(i)
		dests.append(dst)
		newStayConstraint(src, symDefault, p)
		newScaleConstraint(src, scale, offset, dst, symRequired, p)
	}
	p.change(src, 17)
	if dst.value != 1170 {
		panic("Projection test 1 failed!")
	}
	p.change(dst, 1050)
	if src.value != 5 {
		panic("Projection test 2 failed!")
	}
	p.change(scale, 5)
	for i := int32(0); i < n-1; i++ {
		if dests.at(i).value != (i+1)*5+1000 {
			panic("Projection test 3 failed!")
		}
	}
	p.change(offset, 2000)
	for i := int32(0); i < n-1; i++ {
		if dests.at(i).value != (i+1)*5+2000 {
			panic("Projection test 4 failed!")
		}
	}
}

type deltaBlueBench struct{}

func (d *deltaBlueBench) InnerBenchmarkLoop(innerIterations int32) bool {
	chainTest(innerIterations)
	projectionTest(innerIterations)
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("DeltaBlue", &deltaBlueBench{}, os.Args, 9, 1, 5, 1200))
}
