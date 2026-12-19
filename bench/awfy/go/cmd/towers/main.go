package main

import (
	"fmt"
	"os"

	"awfy/internal/harness"
)

type towersDisk struct {
	size int32
	next *towersDisk
}

type towersBench struct {
	piles     [3]*towersDisk
	movesDone int32
}

func (t *towersBench) pushDisk(disk *towersDisk, pile int32) {
	top := t.piles[pile]
	if top != nil && disk.size >= top.size {
		fmt.Fprint(os.Stderr, "Cannot put a big disk on a smaller one")
		os.Exit(1)
	}
	disk.next = top
	t.piles[pile] = disk
}

func (t *towersBench) popDiskFrom(pile int32) *towersDisk {
	top := t.piles[pile]
	if top == nil {
		fmt.Fprint(os.Stderr, "Attempting to remove a disk from an empty pile")
		os.Exit(1)
	}
	t.piles[pile] = top.next
	top.next = nil
	return top
}

func (t *towersBench) moveTopDisk(fromPile, toPile int32) {
	t.pushDisk(t.popDiskFrom(fromPile), toPile)
	t.movesDone++
}

func (t *towersBench) buildTowerAt(pile, disks int32) {
	for i := disks; i >= 0; i-- {
		t.pushDisk(&towersDisk{size: i}, pile)
	}
}

func (t *towersBench) moveDisks(disks, fromPile, toPile int32) {
	if disks == 1 {
		t.moveTopDisk(fromPile, toPile)
	} else {
		otherPile := (3 - fromPile) - toPile
		t.moveDisks(disks-1, fromPile, otherPile)
		t.moveTopDisk(fromPile, toPile)
		t.moveDisks(disks-1, otherPile, toPile)
	}
}

func (t *towersBench) benchmark() int32 {
	t.piles = [3]*towersDisk{}
	t.buildTowerAt(0, 13)
	t.movesDone = 0
	t.moveDisks(13, 0, 1)
	return t.movesDone
}

func (t *towersBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if t.benchmark() != 8191 {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Towers", &towersBench{}, os.Args, 9, 1, 50, 1))
}
