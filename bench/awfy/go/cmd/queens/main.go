package main

import (
	"os"

	"awfy/internal/harness"
)

type queensBench struct {
	freeMaxs  []bool
	freeRows  []bool
	freeMins  []bool
	queenRows []int32
}

func (q *queensBench) queens() bool {
	q.freeRows = make([]bool, 8)
	for i := range q.freeRows {
		q.freeRows[i] = true
	}
	q.freeMaxs = make([]bool, 16)
	for i := range q.freeMaxs {
		q.freeMaxs[i] = true
	}
	q.freeMins = make([]bool, 16)
	for i := range q.freeMins {
		q.freeMins[i] = true
	}
	q.queenRows = make([]int32, 8)
	for i := range q.queenRows {
		q.queenRows[i] = -1
	}
	return q.placeQueen(0)
}

func (q *queensBench) placeQueen(c int32) bool {
	for r := int32(0); r < 8; r++ {
		if q.getRowColumn(r, c) {
			q.queenRows[r] = c
			q.setRowColumn(r, c, false)
			if c == 7 {
				return true
			}
			if q.placeQueen(c + 1) {
				return true
			}
			q.setRowColumn(r, c, true)
		}
	}
	return false
}

func (q *queensBench) getRowColumn(r, c int32) bool {
	return q.freeRows[r] && q.freeMaxs[c+r] && q.freeMins[c-r+7]
}

func (q *queensBench) setRowColumn(r, c int32, v bool) {
	q.freeRows[r] = v
	q.freeMaxs[c+r] = v
	q.freeMins[c-r+7] = v
}

func (q *queensBench) benchmark() bool {
	result := true
	for i := 0; i < 10; i++ {
		result = result && q.queens()
	}
	return result
}

func (q *queensBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if !q.benchmark() {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Queens", &queensBench{}, os.Args, 9, 1, 160, 1))
}
