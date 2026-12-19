package main

import (
	"os"

	"awfy/internal/harness"
)

type sieveBench struct{}

func (s *sieveBench) sieve(flags []bool, size int32) int32 {
	var primeCount int32
	for i := int32(2); i <= size; i++ {
		if flags[i-1] {
			primeCount++
			k := i + i
			for k <= size {
				flags[k-1] = false
				k += i
			}
		}
	}
	return primeCount
}

func (s *sieveBench) benchmark() int32 {
	const numFlags = 5000
	flags := make([]bool, numFlags)
	for i := range flags {
		flags[i] = true
	}
	return s.sieve(flags, numFlags)
}

func (s *sieveBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if s.benchmark() != 669 {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Sieve", &sieveBench{}, os.Args, 9, 1, 500, 1))
}
