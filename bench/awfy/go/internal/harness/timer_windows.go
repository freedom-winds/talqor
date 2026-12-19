//go:build windows

package harness

import (
	"syscall"
	"unsafe"
)

var (
	kernel32                    = syscall.NewLazyDLL("kernel32.dll")
	procQueryPerformanceCounter = kernel32.NewProc("QueryPerformanceCounter")
	procQueryPerformanceFreq    = kernel32.NewProc("QueryPerformanceFrequency")
	qpcFreq                     float64
)

func init() {
	var freq int64
	r, _, _ := procQueryPerformanceFreq.Call(uintptr(unsafe.Pointer(&freq)))
	if r != 0 && freq > 0 {
		qpcFreq = float64(freq)
	}
}

func nowTicks() int64 {
	var c int64
	procQueryPerformanceCounter.Call(uintptr(unsafe.Pointer(&c)))
	return c
}

func elapsedNs(start, end int64) float64 {
	if qpcFreq <= 0 {
		return 0
	}
	return float64(end-start) * 1e9 / qpcFreq
}
