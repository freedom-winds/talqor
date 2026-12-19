package main

import (
	"os"

	"awfy/internal/harness"
)

type element struct {
	val  int32
	next *element
}

func (e *element) length() int32 {
	if e.next == nil {
		return 1
	}
	return 1 + e.next.length()
}

type listBench struct{}

func (l *listBench) makeList(length int32) *element {
	if length == 0 {
		return nil
	}
	e := &element{val: length}
	e.next = l.makeList(length - 1)
	return e
}

func (l *listBench) isShorterThan(x, y *element) bool {
	xTail := x
	yTail := y
	for yTail != nil {
		if xTail == nil {
			return true
		}
		xTail = xTail.next
		yTail = yTail.next
	}
	return false
}

func (l *listBench) tail(x, y, z *element) *element {
	if l.isShorterThan(y, x) {
		return l.tail(
			l.tail(x.next, y, z),
			l.tail(y.next, z, x),
			l.tail(z.next, x, y),
		)
	}
	return z
}

func (l *listBench) benchmark() int32 {
	x := l.makeList(15)
	y := l.makeList(10)
	z := l.makeList(6)
	return l.tail(x, y, z).length()
}

func (l *listBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if l.benchmark() != 10 {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("List", &listBench{}, os.Args, 9, 1, 300, 1))
}
