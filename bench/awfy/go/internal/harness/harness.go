package harness

import (
	"fmt"
	"os"
	"sort"
	"strconv"
)

// Benchmark matches the AWFY harness interface.
type Benchmark interface {
	InnerBenchmarkLoop(innerIterations int32) bool
}

//go:noinline
func makeBench[T any](factory func() T) T {
	return factory()
}

// RunBenchmark parses CLI args, executes warmup and timed samples, and emits the AWFY protocol.
func RunBenchmark(
	name string,
	bench Benchmark,
	args []string,
	defaultSamples int32,
	defaultWarmup int32,
	defaultBatch int32,
	defaultInnerParam int32,
) int {
	samples := defaultSamples
	warmup := defaultWarmup
	batch := defaultBatch
	innerParam := defaultInnerParam

	parseArg := func(idx int, dst *int32) bool {
		if len(args) > idx {
			v, err := strconv.Atoi(args[idx])
			if err != nil {
				return false
			}
			*dst = int32(v)
		}
		return true
	}

	if !parseArg(1, &samples) || !parseArg(2, &warmup) || !parseArg(3, &batch) || !parseArg(4, &innerParam) {
		fmt.Fprintf(os.Stderr, "Invalid AWFY CLI parameters for %s\n", name)
		return 2
	}
	if samples < 1 || warmup < 0 || batch < 1 || innerParam < 1 {
		fmt.Fprintf(os.Stderr, "Invalid AWFY CLI parameters for %s\n", name)
		return 2
	}

	bObj := makeBench(func() Benchmark { return bench })

	for w := int32(0); w < warmup; w++ {
		for b := int32(0); b < batch; b++ {
			if !bObj.InnerBenchmarkLoop(innerParam) {
				fmt.Fprintf(os.Stderr, "FATAL: Checksum verification failed during warmup in %s\n", name)
				return 1
			}
		}
	}

	sampleUS := make([]float64, 0, int(samples))
	for s := int32(0); s < samples; s++ {
		t0 := nowTicks()
		for b := int32(0); b < batch; b++ {
			if !bObj.InnerBenchmarkLoop(innerParam) {
				fmt.Fprintf(os.Stderr, "FATAL: Checksum verification failed in %s\n", name)
				return 1
			}
		}
		t1 := nowTicks()
		ns := elapsedNs(t0, t1)
		usPerIter := (ns / 1000.0) / float64(batch)
		sampleUS = append(sampleUS, usPerIter)
		fmt.Printf("SAMPLE_US=%.4f\n", usPerIter)
	}

	sorted := make([]float64, len(sampleUS))
	copy(sorted, sampleUS)
	sort.Float64s(sorted)
	mid := len(sorted) / 2
	var medianUS float64
	if len(sorted)%2 == 1 {
		medianUS = sorted[mid]
	} else {
		medianUS = 0.5 * (sorted[mid-1] + sorted[mid])
	}

	fmt.Printf(
		"RESULT benchmark=%s samples=%d batch=%d inner=%d median_us=%.4f verified=true\n",
		name, samples, batch, innerParam, medianUS,
	)
	return 0
}
