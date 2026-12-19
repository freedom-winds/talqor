//go:build !windows

package harness

import "time"

var startTime = time.Now()

func nowTicks() int64 {
	return int64(time.Since(startTime))
}

func elapsedNs(start, end int64) float64 {
	return float64(end - start)
}
