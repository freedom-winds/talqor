package main

import (
	"os"

	"awfy/internal/harness"
)

type permuteBench struct {
	count int32
	v     []int32
}

func (p *permuteBench) permute(n int32) {
	p.count++
	if n != 0 {
		n1 := n - 1
		p.permute(n1)
		for i := n1; i >= 0; i-- {
			p.swap(n1, i)
			p.permute(n1)
			p.swap(n1, i)
		}
	}
}

func (p *permuteBench) swap(i, j int32) {
	tmp := p.v[i]
	p.v[i] = p.v[j]
	p.v[j] = tmp
}

func (p *permuteBench) benchmark() int32 {
	p.count = 0
	p.v = make([]int32, 6)
	p.permute(6)
	return p.count
}

func (p *permuteBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if p.benchmark() != 8660 {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Permute", &permuteBench{}, os.Args, 9, 1, 100, 1))
}
