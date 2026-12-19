package main

import (
	"fmt"
	"math"
	"os"

	"awfy/internal/harness"
)

const (
	minX            = 0.0
	minY            = 0.0
	maxX            = 1000.0
	maxY            = 1000.0
	minZ            = 0.0
	maxZ            = 10.0
	proximityRadius = 1.0
	goodVoxelSize   = proximityRadius * 2.0
)

func compareNumbers(a, b float64) int32 {
	if a == b {
		return 0
	}
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	if a == a {
		return 1
	}
	return -1
}

type vector2D struct {
	x, y float64
}

func (v vector2D) plus(other vector2D) vector2D {
	return vector2D{x: v.x + other.x, y: v.y + other.y}
}

func (v vector2D) minus(other vector2D) vector2D {
	return vector2D{x: v.x - other.x, y: v.y - other.y}
}

func (v vector2D) compareTo(other vector2D) int32 {
	res := compareNumbers(v.x, other.x)
	if res != 0 {
		return res
	}
	return compareNumbers(v.y, other.y)
}

type vector3D struct {
	x, y, z float64
}

func (v vector3D) plus(other vector3D) vector3D {
	return vector3D{x: v.x + other.x, y: v.y + other.y, z: v.z + other.z}
}

func (v vector3D) minus(other vector3D) vector3D {
	return vector3D{x: v.x - other.x, y: v.y - other.y, z: v.z - other.z}
}

func (v vector3D) dot(other vector3D) float64 {
	return v.x*other.x + v.y*other.y + v.z*other.z
}

func (v vector3D) squaredMagnitude() float64 { return v.dot(v) }
func (v vector3D) magnitude() float64        { return math.Sqrt(v.squaredMagnitude()) }

func (v vector3D) times(amount float64) vector3D {
	return vector3D{x: v.x * amount, y: v.y * amount, z: v.z * amount}
}

var (
	horizontal = vector2D{x: goodVoxelSize, y: 0.0}
	vertical   = vector2D{x: 0.0, y: goodVoxelSize}
)

type rbColor uint8

const (
	colorRed rbColor = iota
	colorBlack
)

type ordered[T any] interface {
	compareTo(other T) int32
}

type rbNode[K ordered[K], V any] struct {
	key    K
	value  V
	left   *rbNode[K, V]
	right  *rbNode[K, V]
	parent *rbNode[K, V]
	color  rbColor
}

type insertResult[K ordered[K], V any] struct {
	isNewEntry bool
	newNode    *rbNode[K, V]
	oldValue   V
	hasOld     bool
}

type redBlackTree[K ordered[K], V any] struct {
	root *rbNode[K, V]
}

func treeMinimum[K ordered[K], V any](x *rbNode[K, V]) *rbNode[K, V] {
	current := x
	for current.left != nil {
		current = current.left
	}
	return current
}

func treeSuccessor[K ordered[K], V any](x *rbNode[K, V]) *rbNode[K, V] {
	if x.right != nil {
		return treeMinimum(x.right)
	}
	y := x.parent
	for y != nil && x == y.right {
		x = y
		y = y.parent
	}
	return y
}

func (t *redBlackTree[K, V]) findNode(key K) *rbNode[K, V] {
	current := t.root
	for current != nil {
		cmp := key.compareTo(current.key)
		if cmp == 0 {
			return current
		}
		if cmp < 0 {
			current = current.left
		} else {
			current = current.right
		}
	}
	return nil
}

func (t *redBlackTree[K, V]) treeInsert(key K, value V) insertResult[K, V] {
	var y *rbNode[K, V]
	x := t.root
	for x != nil {
		y = x
		cmp := key.compareTo(x.key)
		if cmp < 0 {
			x = x.left
		} else if cmp > 0 {
			x = x.right
		} else {
			oldVal := x.value
			x.value = value
			return insertResult[K, V]{isNewEntry: false, oldValue: oldVal, hasOld: true}
		}
	}
	z := &rbNode[K, V]{key: key, value: value, parent: y, color: colorRed}
	if y == nil {
		t.root = z
	} else if key.compareTo(y.key) < 0 {
		y.left = z
	} else {
		y.right = z
	}
	return insertResult[K, V]{isNewEntry: true, newNode: z}
}

func (t *redBlackTree[K, V]) leftRotate(x *rbNode[K, V]) {
	y := x.right
	x.right = y.left
	if y.left != nil {
		y.left.parent = x
	}
	y.parent = x.parent
	if x.parent == nil {
		t.root = y
	} else if x == x.parent.left {
		x.parent.left = y
	} else {
		x.parent.right = y
	}
	y.left = x
	x.parent = y
}

func (t *redBlackTree[K, V]) rightRotate(y *rbNode[K, V]) {
	x := y.left
	y.left = x.right
	if x.right != nil {
		x.right.parent = y
	}
	x.parent = y.parent
	if y.parent == nil {
		t.root = x
	} else if y == y.parent.left {
		y.parent.left = x
	} else {
		y.parent.right = x
	}
	x.right = y
	y.parent = x
}

func (t *redBlackTree[K, V]) removeFixup(x, xParent *rbNode[K, V]) {
	for x != t.root && (x == nil || x.color == colorBlack) {
		if x == xParent.left {
			w := xParent.right
			if w.color == colorRed {
				w.color = colorBlack
				xParent.color = colorRed
				t.leftRotate(xParent)
				w = xParent.right
			}
			if (w.left == nil || w.left.color == colorBlack) &&
				(w.right == nil || w.right.color == colorBlack) {
				w.color = colorRed
				x = xParent
				xParent = x.parent
			} else {
				if w.right == nil || w.right.color == colorBlack {
					w.left.color = colorBlack
					w.color = colorRed
					t.rightRotate(w)
					w = xParent.right
				}
				w.color = xParent.color
				xParent.color = colorBlack
				if w.right != nil {
					w.right.color = colorBlack
				}
				t.leftRotate(xParent)
				x = t.root
				xParent = x.parent
			}
		} else {
			w := xParent.left
			if w.color == colorRed {
				w.color = colorBlack
				xParent.color = colorRed
				t.rightRotate(xParent)
				w = xParent.left
			}
			if (w.right == nil || w.right.color == colorBlack) &&
				(w.left == nil || w.left.color == colorBlack) {
				w.color = colorRed
				x = xParent
				xParent = x.parent
			} else {
				if w.left == nil || w.left.color == colorBlack {
					w.right.color = colorBlack
					w.color = colorRed
					t.leftRotate(w)
					w = xParent.left
				}
				w.color = xParent.color
				xParent.color = colorBlack
				if w.left != nil {
					w.left.color = colorBlack
				}
				t.rightRotate(xParent)
				x = t.root
				xParent = x.parent
			}
		}
	}
	if x != nil {
		x.color = colorBlack
	}
}

func (t *redBlackTree[K, V]) put(key K, value V) (V, bool) {
	res := t.treeInsert(key, value)
	if !res.isNewEntry {
		return res.oldValue, res.hasOld
	}
	x := res.newNode
	for x != t.root && x.parent.color == colorRed {
		if x.parent == x.parent.parent.left {
			y := x.parent.parent.right
			if y != nil && y.color == colorRed {
				x.parent.color = colorBlack
				y.color = colorBlack
				x.parent.parent.color = colorRed
				x = x.parent.parent
			} else {
				if x == x.parent.right {
					x = x.parent
					t.leftRotate(x)
				}
				x.parent.color = colorBlack
				x.parent.parent.color = colorRed
				t.rightRotate(x.parent.parent)
			}
		} else {
			y := x.parent.parent.left
			if y != nil && y.color == colorRed {
				x.parent.color = colorBlack
				y.color = colorBlack
				x.parent.parent.color = colorRed
				x = x.parent.parent
			} else {
				if x == x.parent.left {
					x = x.parent
					t.rightRotate(x)
				}
				x.parent.color = colorBlack
				x.parent.parent.color = colorRed
				t.leftRotate(x.parent.parent)
			}
		}
	}
	t.root.color = colorBlack
	var zero V
	return zero, false
}

func (t *redBlackTree[K, V]) remove(key K) (V, bool) {
	z := t.findNode(key)
	var zero V
	if z == nil {
		return zero, false
	}
	y := z
	if z.left != nil && z.right != nil {
		y = treeSuccessor(z)
	}
	x := y.right
	if y.left != nil {
		x = y.left
	}
	var xParent *rbNode[K, V]
	if x != nil {
		x.parent = y.parent
		xParent = x.parent
	} else {
		xParent = y.parent
	}
	if y.parent == nil {
		t.root = x
	} else if y == y.parent.left {
		y.parent.left = x
	} else {
		y.parent.right = x
	}
	if y != z {
		if y.color == colorBlack {
			t.removeFixup(x, xParent)
		}
		y.parent = z.parent
		y.color = z.color
		y.left = z.left
		y.right = z.right
		if z.left != nil {
			z.left.parent = y
		}
		if z.right != nil {
			z.right.parent = y
		}
		if z.parent != nil {
			if z.parent.left == z {
				z.parent.left = y
			} else {
				z.parent.right = y
			}
		} else {
			t.root = y
		}
	} else if y.color == colorBlack {
		t.removeFixup(x, xParent)
	}
	return z.value, true
}

func (t *redBlackTree[K, V]) get(key K) (V, bool) {
	n := t.findNode(key)
	if n == nil {
		var zero V
		return zero, false
	}
	return n.value, true
}

func (t *redBlackTree[K, V]) forEach(fn func(K, V)) {
	if t.root == nil {
		return
	}
	current := treeMinimum(t.root)
	for current != nil {
		fn(current.key, current.value)
		current = treeSuccessor(current)
	}
}

type callSign struct {
	value int32
}

func (c callSign) compareTo(other callSign) int32 {
	if c.value == other.value {
		return 0
	}
	if c.value < other.value {
		return -1
	}
	return 1
}

type collision struct {
	aircraftA callSign
	aircraftB callSign
	position  vector3D
}

type motion struct {
	callSign callSign
	posOne   vector3D
	posTwo   vector3D
}

func (m motion) delta() vector3D {
	return m.posTwo.minus(m.posOne)
}

func (m motion) findIntersection(other motion) (vector3D, bool) {
	init1 := m.posOne
	init2 := other.posOne
	vec1 := m.delta()
	vec2 := other.delta()
	radius := proximityRadius

	a := vec2.minus(vec1).squaredMagnitude()
	if a != 0.0 {
		b := 2.0 * init1.minus(init2).dot(vec1.minus(vec2))
		c := -radius*radius + init2.minus(init1).squaredMagnitude()
		discr := b*b - 4.0*a*c
		if discr < 0.0 {
			return vector3D{}, false
		}
		v1 := (-b - math.Sqrt(discr)) / (2.0 * a)
		v2 := (-b + math.Sqrt(discr)) / (2.0 * a)
		if v1 <= v2 && ((v1 <= 1.0 && 1.0 <= v2) || (v1 <= 0.0 && 0.0 <= v2) || (0.0 <= v1 && v2 <= 1.0)) {
			v := v1
			if v1 <= 0.0 {
				v = 0.0
			}
			result1 := init1.plus(vec1.times(v))
			result2 := init2.plus(vec2.times(v))
			result := result1.plus(result2).times(0.5)
			if result.x >= minX && result.x <= maxX &&
				result.y >= minY && result.y <= maxY &&
				result.z >= minZ && result.z <= maxZ {
				return result, true
			}
		}
		return vector3D{}, false
	}

	dist := init2.minus(init1).magnitude()
	if dist <= radius {
		return init1.plus(init2).times(0.5), true
	}
	return vector3D{}, false
}

type aircraft struct {
	callSign callSign
	position vector3D
}

func isInVoxel(voxel vector2D, m motion) bool {
	if voxel.x > maxX || voxel.x < minX || voxel.y > maxY || voxel.y < minY {
		return false
	}
	init := m.posOne
	fin := m.posTwo
	vs := goodVoxelSize
	r := proximityRadius / 2.0
	infPos := math.Inf(1)
	infNeg := -infPos

	vx := voxel.x
	x0 := init.x
	xv := fin.x - init.x

	vy := voxel.y
	y0 := init.y
	yv := fin.y - init.y

	var lowX, highX float64
	if xv == 0.0 {
		if (vx - r - x0) < 0.0 {
			lowX = infNeg
		} else {
			lowX = infPos
		}
		if (vx + vs + r - x0) < 0.0 {
			highX = infNeg
		} else {
			highX = infPos
		}
	} else {
		lowX = (vx - r - x0) / xv
		highX = (vx + vs + r - x0) / xv
	}
	if xv < 0.0 {
		lowX, highX = highX, lowX
	}

	var lowY, highY float64
	if yv == 0.0 {
		if (vy - r - y0) < 0.0 {
			lowY = infNeg
		} else {
			lowY = infPos
		}
		if (vy + vs + r - y0) < 0.0 {
			highY = infNeg
		} else {
			highY = infPos
		}
	} else {
		lowY = (vy - r - y0) / yv
		highY = (vy + vs + r - y0) / yv
	}
	if yv < 0.0 {
		lowY, highY = highY, lowY
	}

	xOK := (xv == 0.0 && vx <= x0+r && x0-r <= vx+vs) ||
		(lowX <= 1.0 && 1.0 <= highX) ||
		(lowX <= 0.0 && 0.0 <= highX) ||
		(0.0 <= lowX && highX <= 1.0)
	yOK := (yv == 0.0 && vy <= y0+r && y0-r <= vy+vs) ||
		(lowY <= 1.0 && 1.0 <= highY) ||
		(lowY <= 0.0 && 0.0 <= highY) ||
		(0.0 <= lowY && highY <= 1.0)
	xyOK := xv == 0.0 || yv == 0.0 ||
		(lowY <= highX && highX <= highY) ||
		(lowY <= lowX && lowX <= highY) ||
		(lowX <= lowY && highY <= highX)
	return xOK && yOK && xyOK
}

func voxelHash(position vector3D) vector2D {
	xDiv := math.Floor(position.x / goodVoxelSize)
	yDiv := math.Floor(position.y / goodVoxelSize)
	x := goodVoxelSize * xDiv
	y := goodVoxelSize * yDiv
	if position.x < 0.0 {
		x -= goodVoxelSize
	}
	if position.y < 0.0 {
		y -= goodVoxelSize
	}
	return vector2D{x: x, y: y}
}

type voxelMap = redBlackTree[vector2D, *[]motion]

func putIntoMap(vm *voxelMap, voxel vector2D, m motion) {
	existing, ok := vm.get(voxel)
	if !ok {
		bucket := []motion{m}
		vm.put(voxel, &bucket)
	} else {
		*existing = append(*existing, m)
	}
}

func recurse(vm *voxelMap, seen *redBlackTree[vector2D, bool], nextVoxel vector2D, m motion) {
	if !isInVoxel(nextVoxel, m) {
		return
	}
	if prev, ok := seen.put(nextVoxel, true); ok && prev {
		return
	}
	putIntoMap(vm, nextVoxel, m)
	recurse(vm, seen, nextVoxel.minus(horizontal), m)
	recurse(vm, seen, nextVoxel.plus(horizontal), m)
	recurse(vm, seen, nextVoxel.minus(vertical), m)
	recurse(vm, seen, nextVoxel.plus(vertical), m)
	recurse(vm, seen, nextVoxel.minus(horizontal).minus(vertical), m)
	recurse(vm, seen, nextVoxel.minus(horizontal).plus(vertical), m)
	recurse(vm, seen, nextVoxel.plus(horizontal).minus(vertical), m)
	recurse(vm, seen, nextVoxel.plus(horizontal).plus(vertical), m)
}

func reduceCollisionSet(motions []motion) []*[]motion {
	var vm voxelMap
	for _, m := range motions {
		var seen redBlackTree[vector2D, bool]
		recurse(&vm, &seen, voxelHash(m.posOne), m)
	}
	var result []*[]motion
	vm.forEach(func(_ vector2D, list *[]motion) {
		if len(*list) > 1 {
			result = append(result, list)
		}
	})
	return result
}

type collisionDetector struct {
	state redBlackTree[callSign, vector3D]
}

func (cd *collisionDetector) handleNewFrame(frame []aircraft) []collision {
	motions := make([]motion, 0, len(frame))
	var seen redBlackTree[callSign, bool]

	for _, ac := range frame {
		oldPos, hasOld := cd.state.put(ac.callSign, ac.position)
		newPos := ac.position
		seen.put(ac.callSign, true)
		start := newPos
		if hasOld {
			start = oldPos
		}
		motions = append(motions, motion{callSign: ac.callSign, posOne: start, posTwo: newPos})
	}

	var toRemove []callSign
	cd.state.forEach(func(key callSign, _ vector3D) {
		if v, ok := seen.get(key); !ok || !v {
			toRemove = append(toRemove, key)
		}
	})
	for _, key := range toRemove {
		cd.state.remove(key)
	}

	allReduced := reduceCollisionSet(motions)
	var collisions []collision
	for _, reducedPtr := range allReduced {
		reduced := *reducedPtr
		for i := 0; i < len(reduced); i++ {
			m1 := reduced[i]
			for j := i + 1; j < len(reduced); j++ {
				m2 := reduced[j]
				if hit, ok := m1.findIntersection(m2); ok {
					collisions = append(collisions, collision{
						aircraftA: m1.callSign,
						aircraftB: m2.callSign,
						position:  hit,
					})
				}
			}
		}
	}
	return collisions
}

type simulator struct {
	aircraft []callSign
}

func newSimulator(numAircraft int32) simulator {
	ac := make([]callSign, numAircraft)
	for i := int32(0); i < numAircraft; i++ {
		ac[i] = callSign{value: i}
	}
	return simulator{aircraft: ac}
}

func (s *simulator) simulate(t float64) []aircraft {
	frame := make([]aircraft, 0, len(s.aircraft))
	for i := 0; i < len(s.aircraft); i += 2 {
		frame = append(frame, aircraft{
			callSign: s.aircraft[i],
			position: vector3D{x: t, y: math.Cos(t)*2.0 + float64(i)*3.0, z: 10.0},
		})
		frame = append(frame, aircraft{
			callSign: s.aircraft[i+1],
			position: vector3D{x: t, y: math.Sin(t)*2.0 + float64(i)*3.0, z: 10.0},
		})
	}
	return frame
}

func runCD(numAircraft int32) int32 {
	const numFrames = 200
	sim := newSimulator(numAircraft)
	var detector collisionDetector
	var actualCollisions int32
	for i := int32(0); i < numFrames; i++ {
		t := float64(i) / 10.0
		actualCollisions += int32(len(detector.handleNewFrame(sim.simulate(t))))
	}
	return actualCollisions
}

type cdBench struct{}

func verifyCollisions(actual, numAircraft int32) bool {
	switch numAircraft {
	case 1000, 500:
		return actual == 14484
	case 250:
		return actual == 10830
	case 200:
		return actual == 8655
	case 100:
		return actual == 4305
	case 10:
		return actual == 390
	case 2:
		return actual == 42
	default:
		fmt.Fprintf(os.Stderr, "No verification result for %d found; got %d\n", numAircraft, actual)
		return false
	}
}

func (c *cdBench) InnerBenchmarkLoop(numAircraft int32) bool {
	return verifyCollisions(runCD(numAircraft), numAircraft)
}

// === AWFY HARNESS ===
func main() {
	os.Exit(harness.RunBenchmark("CD", &cdBench{}, os.Args, 9, 1, 2, 100))
}
