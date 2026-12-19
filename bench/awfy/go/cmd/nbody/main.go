package main

import (
	"fmt"
	"math"
	"os"

	"awfy/internal/harness"
)

const (
	nbodyPi          = 3.141592653589793
	nbodySolarMass   = 4.0 * nbodyPi * nbodyPi
	nbodyDaysPerYear = 365.24
	bodiesSize       = 5
)

type body struct {
	x, y, z    float64
	vx, vy, vz float64
	mass       float64
}

func makeBody(x, y, z, vx, vy, vz, mass float64) body {
	return body{
		x:    x,
		y:    y,
		z:    z,
		vx:   vx * nbodyDaysPerYear,
		vy:   vy * nbodyDaysPerYear,
		vz:   vz * nbodyDaysPerYear,
		mass: mass * nbodySolarMass,
	}
}

func (b *body) offsetMomentum(px, py, pz float64) {
	b.vx = -(px / nbodySolarMass)
	b.vy = -(py / nbodySolarMass)
	b.vz = -(pz / nbodySolarMass)
}

func jupiter() body {
	return makeBody(
		4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
		1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05,
		9.54791938424326609e-04,
	)
}

func saturn() body {
	return makeBody(
		8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
		-2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05,
		2.85885980666130812e-04,
	)
}

func uranus() body {
	return makeBody(
		1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
		2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05,
		4.36624404335156298e-05,
	)
}

func neptune() body {
	return makeBody(
		1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
		2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05,
		5.15138902046611451e-05,
	)
}

func sun() body {
	return makeBody(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0)
}

type nBodySystem struct {
	bodies [bodiesSize]body
}

func newNBodySystem() nBodySystem {
	bodies := [bodiesSize]body{sun(), jupiter(), saturn(), uranus(), neptune()}
	var px, py, pz float64
	for i := 0; i < bodiesSize; i++ {
		px += bodies[i].vx * bodies[i].mass
		py += bodies[i].vy * bodies[i].mass
		pz += bodies[i].vz * bodies[i].mass
	}
	bodies[0].offsetMomentum(px, py, pz)
	return nBodySystem{bodies: bodies}
}

func (s *nBodySystem) advance(dt float64) {
	for i := 0; i < bodiesSize; i++ {
		iBody := &s.bodies[i]
		for j := i + 1; j < bodiesSize; j++ {
			jBody := &s.bodies[j]
			dx := iBody.x - jBody.x
			dy := iBody.y - jBody.y
			dz := iBody.z - jBody.z

			dSquared := (dx * dx) + (dy * dy) + (dz * dz)
			distance := math.Sqrt(dSquared)
			mag := dt / (dSquared * distance)

			iBody.vx -= dx * jBody.mass * mag
			iBody.vy -= dy * jBody.mass * mag
			iBody.vz -= dz * jBody.mass * mag

			jBody.vx += dx * iBody.mass * mag
			jBody.vy += dy * iBody.mass * mag
			jBody.vz += dz * iBody.mass * mag
		}
	}

	for i := 0; i < bodiesSize; i++ {
		b := &s.bodies[i]
		b.x += dt * b.vx
		b.y += dt * b.vy
		b.z += dt * b.vz
	}
}

func (s *nBodySystem) energy() float64 {
	e := 0.0
	for i := 0; i < bodiesSize; i++ {
		iBody := &s.bodies[i]
		e += 0.5 * iBody.mass * ((iBody.vx * iBody.vx) + (iBody.vy * iBody.vy) + (iBody.vz * iBody.vz))
		for j := i + 1; j < bodiesSize; j++ {
			jBody := &s.bodies[j]
			dx := iBody.x - jBody.x
			dy := iBody.y - jBody.y
			dz := iBody.z - jBody.z
			distance := math.Sqrt((dx * dx) + (dy * dy) + (dz * dz))
			e -= (iBody.mass * jBody.mass) / distance
		}
	}
	return e
}

type nBodyBench struct{}

func (n *nBodyBench) verifyResult(result float64, innerIterations int32) bool {
	var expected float64
	switch innerIterations {
	case 1:
		expected = -0.16907495402506745
	case 1000:
		expected = -0.169087605234606
	case 2500:
		expected = -0.16904494640912998
	case 6000:
		expected = -0.16906451438666262
	case 15000:
		expected = -0.169057006678299
	case 40000:
		expected = -0.16905240492390325
	case 100000:
		expected = -0.16907985939165887
	case 250000:
		expected = -0.1690859889909308
	case 600000:
		expected = -0.16909732952327347
	case 1500000:
		expected = -0.1690571525383204
	case 4000000:
		expected = -0.1690492626284344
	case 10000000:
		expected = -0.1690778416543499
	case 16000000:
		expected = -0.1690175726653723
	default:
		fmt.Printf("No verification result for %d found\n", innerIterations)
		fmt.Printf("Result is: %g\n", result)
		return false
	}
	return math.Abs(result-expected) < 1e-12
}

func (n *nBodyBench) InnerBenchmarkLoop(innerIterations int32) bool {
	system := newNBodySystem()
	for i := int32(0); i < innerIterations; i++ {
		system.advance(0.01)
	}
	return n.verifyResult(system.energy(), innerIterations)
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("NBody", &nBodyBench{}, os.Args, 9, 1, 1, 100000))
}
