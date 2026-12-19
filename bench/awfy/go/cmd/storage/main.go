package main

import (
	"os"

	"awfy/internal/harness"
	"awfy/internal/som"
)

type arrayTree struct {
	children []arrayTree
}

type storageBench struct {
	count int32
}

func (s *storageBench) buildTreeDepth(depth int32, random *som.Random) []arrayTree {
	s.count++
	if depth == 1 {
		return make([]arrayTree, (random.Next()%10)+1)
	}
	arr := make([]arrayTree, 4)
	for i := 0; i < 4; i++ {
		arr[i].children = s.buildTreeDepth(depth-1, random)
	}
	return arr
}

func (s *storageBench) benchmark() int32 {
	random := som.NewRandom()
	s.count = 0
	_ = s.buildTreeDepth(7, &random)
	return s.count
}

func (s *storageBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if s.benchmark() != 5461 {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Storage", &storageBench{}, os.Args, 9, 1, 50, 1))
}
