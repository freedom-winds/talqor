package main

import (
	"fmt"
	"os"

	"awfy/internal/harness"
)

type mandelbrotBench struct{}

func (m *mandelbrotBench) InnerBenchmarkLoop(innerIterations int32) bool {
	return m.verifyResult(m.mandelbrot(innerIterations), innerIterations)
}

func (m *mandelbrotBench) verifyResult(result int32, innerIterations int32) bool {
	if innerIterations == 500 {
		return result == 191
	}
	if innerIterations == 750 {
		return result == 50
	}
	if innerIterations == 1 {
		return result == 128
	}
	fmt.Printf("No verification result for %d found\n", innerIterations)
	fmt.Printf("Result is: %d\n", result)
	return false
}

func (m *mandelbrotBench) mandelbrot(size int32) int32 {
	var sum int32
	var byteAcc int32
	var bitNum int32
	var y int32

	for y < size {
		ci := (2.0 * float64(y) / float64(size)) - 1.0
		var x int32

		for x < size {
			zr := 0.0
			zrzr := 0.0
			zi := 0.0
			zizi := 0.0
			cr := (2.0 * float64(x) / float64(size)) - 1.5

			var z int32
			notDone := true
			var escape int32
			for notDone && z < 50 {
				zr = zrzr - zizi + cr
				zi = (2.0 * zr * zi) + ci

				zrzr = zr * zr
				zizi = zi * zi

				if zrzr+zizi > 4.0 {
					notDone = false
					escape = 1
				}
				z++
			}

			byteAcc = (byteAcc << 1) + escape
			bitNum++

			if bitNum == 8 {
				sum ^= byteAcc
				byteAcc = 0
				bitNum = 0
			} else if x == size-1 {
				byteAcc <<= (8 - bitNum)
				sum ^= byteAcc
				byteAcc = 0
				bitNum = 0
			}
			x++
		}
		y++
	}
	return sum
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Mandelbrot", &mandelbrotBench{}, os.Args, 9, 1, 1, 500))
}
