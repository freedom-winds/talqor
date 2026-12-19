package main

import (
	"os"

	"awfy/internal/harness"
	"awfy/internal/som"
)

type ball struct {
	x    int32
	y    int32
	xVel int32
	yVel int32
}

func newBall(r *som.Random) ball {
	return ball{
		x:    r.Next() % 500,
		y:    r.Next() % 500,
		xVel: (r.Next() % 300) - 150,
		yVel: (r.Next() % 300) - 150,
	}
}

func absInt32(v int32) int32 {
	if v < 0 {
		return -v
	}
	return v
}

func (b *ball) bounce() bool {
	const xLimit int32 = 500
	const yLimit int32 = 500
	bounced := false

	b.x += b.xVel
	b.y += b.yVel
	if b.x > xLimit {
		b.x = xLimit
		b.xVel = -absInt32(b.xVel)
		bounced = true
	}
	if b.x < 0 {
		b.x = 0
		b.xVel = absInt32(b.xVel)
		bounced = true
	}
	if b.y > yLimit {
		b.y = yLimit
		b.yVel = -absInt32(b.yVel)
		bounced = true
	}
	if b.y < 0 {
		b.y = 0
		b.yVel = absInt32(b.yVel)
		bounced = true
	}
	return bounced
}

type bounceBench struct{}

func (b *bounceBench) benchmark() int32 {
	random := som.NewRandom()
	const ballCount = 100
	var bounces int32
	var balls [ballCount]ball

	for i := range balls {
		balls[i] = newBall(&random)
	}
	for j := 0; j < 50; j++ {
		for i := range balls {
			if balls[i].bounce() {
				bounces++
			}
		}
	}
	return bounces
}

func (b *bounceBench) InnerBenchmarkLoop(innerIterations int32) bool {
	for i := int32(0); i < innerIterations; i++ {
		if b.benchmark() != 1331 {
			return false
		}
	}
	return true
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("Bounce", &bounceBench{}, os.Args, 9, 1, 500, 1))
}
