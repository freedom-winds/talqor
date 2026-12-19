'use strict';

const { Benchmark, runBenchmark } = require('./harness');

const MIN_X = 0.0;
const MIN_Y = 0.0;
const MAX_X = 1000.0;
const MAX_Y = 1000.0;
const MIN_Z = 0.0;
const MAX_Z = 10.0;
const PROXIMITY_RADIUS = 1.0;
const GOOD_VOXEL_SIZE = PROXIMITY_RADIUS * 2.0;

function compareNumbers(a, b) {
  if (a === b) return 0;
  if (a < b) return -1;
  if (a > b) return 1;
  return a === a ? 1 : -1;
}

class Vector2D {
  constructor(x, y) { this.x = x; this.y = y; }
  plus(other) { return new Vector2D(this.x + other.x, this.y + other.y); }
  minus(other) { return new Vector2D(this.x - other.x, this.y - other.y); }
  compareTo(other) {
    const res = compareNumbers(this.x, other.x);
    return res !== 0 ? res : compareNumbers(this.y, other.y);
  }
}

class Vector3D {
  constructor(x, y, z) { this.x = x; this.y = y; this.z = z; }
  plus(other) { return new Vector3D(this.x + other.x, this.y + other.y, this.z + other.z); }
  minus(other) { return new Vector3D(this.x - other.x, this.y - other.y, this.z - other.z); }
  dot(other) { return this.x * other.x + this.y * other.y + this.z * other.z; }
  squaredMagnitude() { return this.dot(this); }
  magnitude() { return Math.sqrt(this.squaredMagnitude()); }
  times(amount) { return new Vector3D(this.x * amount, this.y * amount, this.z * amount); }
}

const HORIZONTAL = new Vector2D(GOOD_VOXEL_SIZE, 0.0);
const VERTICAL = new Vector2D(0.0, GOOD_VOXEL_SIZE);
const RED = 0;
const BLACK = 1;

class RbNode {
  constructor(key, value) {
    this.key = key;
    this.value = value;
    this.left = null;
    this.right = null;
    this.parent = null;
    this.color = RED;
  }
}

class RedBlackTree {
  constructor() { this.root = null; }

  static treeMinimum(x) {
    let cur = x;
    while (cur.left !== null) cur = cur.left;
    return cur;
  }

  static successor(x) {
    if (x.right !== null) return RedBlackTree.treeMinimum(x.right);
    let y = x.parent;
    while (y !== null && x === y.right) { x = y; y = y.parent; }
    return y;
  }

  findNode(key) {
    let cur = this.root;
    while (cur !== null) {
      const cmp = key.compareTo(cur.key);
      if (cmp === 0) return cur;
      cur = cmp < 0 ? cur.left : cur.right;
    }
    return null;
  }

  treeInsert(key, value) {
    let y = null;
    let x = this.root;
    while (x !== null) {
      y = x;
      const cmp = key.compareTo(x.key);
      if (cmp < 0) x = x.left;
      else if (cmp > 0) x = x.right;
      else {
        const oldVal = x.value;
        x.value = value;
        return [false, null, oldVal];
      }
    }
    const z = new RbNode(key, value);
    z.parent = y;
    if (y === null) this.root = z;
    else if (key.compareTo(y.key) < 0) y.left = z;
    else y.right = z;
    return [true, z, null];
  }

  leftRotate(x) {
    const y = x.right;
    x.right = y.left;
    if (y.left !== null) y.left.parent = x;
    y.parent = x.parent;
    if (x.parent === null) this.root = y;
    else if (x === x.parent.left) x.parent.left = y;
    else x.parent.right = y;
    y.left = x;
    x.parent = y;
  }

  rightRotate(y) {
    const x = y.left;
    y.left = x.right;
    if (x.right !== null) x.right.parent = y;
    x.parent = y.parent;
    if (y.parent === null) this.root = x;
    else if (y === y.parent.left) y.parent.left = x;
    else y.parent.right = x;
    x.right = y;
    y.parent = x;
  }

  removeFixup(x, xParent) {
    while (x !== this.root && (x === null || x.color === BLACK)) {
      if (x === xParent.left) {
        let w = xParent.right;
        if (w.color === RED) {
          w.color = BLACK;
          xParent.color = RED;
          this.leftRotate(xParent);
          w = xParent.right;
        }
        if ((w.left === null || w.left.color === BLACK) &&
            (w.right === null || w.right.color === BLACK)) {
          w.color = RED;
          x = xParent;
          xParent = x.parent;
        } else {
          if (w.right === null || w.right.color === BLACK) {
            w.left.color = BLACK;
            w.color = RED;
            this.rightRotate(w);
            w = xParent.right;
          }
          w.color = xParent.color;
          xParent.color = BLACK;
          if (w.right !== null) w.right.color = BLACK;
          this.leftRotate(xParent);
          x = this.root;
          xParent = x.parent;
        }
      } else {
        let w = xParent.left;
        if (w.color === RED) {
          w.color = BLACK;
          xParent.color = RED;
          this.rightRotate(xParent);
          w = xParent.left;
        }
        if ((w.right === null || w.right.color === BLACK) &&
            (w.left === null || w.left.color === BLACK)) {
          w.color = RED;
          x = xParent;
          xParent = x.parent;
        } else {
          if (w.left === null || w.left.color === BLACK) {
            w.right.color = BLACK;
            w.color = RED;
            this.leftRotate(w);
            w = xParent.left;
          }
          w.color = xParent.color;
          xParent.color = BLACK;
          if (w.left !== null) w.left.color = BLACK;
          this.rightRotate(xParent);
          x = this.root;
          xParent = x.parent;
        }
      }
    }
    if (x !== null) x.color = BLACK;
  }

  put(key, value) {
    const [isNew, newNode, oldVal] = this.treeInsert(key, value);
    if (!isNew) return oldVal;
    let x = newNode;
    while (x !== this.root && x.parent.color === RED) {
      if (x.parent === x.parent.parent.left) {
        const y = x.parent.parent.right;
        if (y !== null && y.color === RED) {
          x.parent.color = BLACK;
          y.color = BLACK;
          x.parent.parent.color = RED;
          x = x.parent.parent;
        } else {
          if (x === x.parent.right) { x = x.parent; this.leftRotate(x); }
          x.parent.color = BLACK;
          x.parent.parent.color = RED;
          this.rightRotate(x.parent.parent);
        }
      } else {
        const y = x.parent.parent.left;
        if (y !== null && y.color === RED) {
          x.parent.color = BLACK;
          y.color = BLACK;
          x.parent.parent.color = RED;
          x = x.parent.parent;
        } else {
          if (x === x.parent.left) { x = x.parent; this.rightRotate(x); }
          x.parent.color = BLACK;
          x.parent.parent.color = RED;
          this.leftRotate(x.parent.parent);
        }
      }
    }
    this.root.color = BLACK;
    return null;
  }

  remove(key) {
    const z = this.findNode(key);
    if (z === null) return null;
    const y = (z.left === null || z.right === null) ? z : RedBlackTree.successor(z);
    const x = y.left !== null ? y.left : y.right;
    const xParent = y.parent;
    if (x !== null) x.parent = y.parent;
    if (y.parent === null) this.root = x;
    else if (y === y.parent.left) y.parent.left = x;
    else y.parent.right = x;
    if (y !== z) {
      if (y.color === BLACK) this.removeFixup(x, xParent);
      y.parent = z.parent;
      y.color = z.color;
      y.left = z.left;
      y.right = z.right;
      if (z.left !== null) z.left.parent = y;
      if (z.right !== null) z.right.parent = y;
      if (z.parent !== null) {
        if (z.parent.left === z) z.parent.left = y;
        else z.parent.right = y;
      } else {
        this.root = y;
      }
    } else if (y.color === BLACK) {
      this.removeFixup(x, xParent);
    }
    return z.value;
  }

  get(key) {
    const n = this.findNode(key);
    return n === null ? null : n.value;
  }

  forEach(fn) {
    if (this.root === null) return;
    let cur = RedBlackTree.treeMinimum(this.root);
    while (cur !== null) {
      fn(cur.key, cur.value);
      cur = RedBlackTree.successor(cur);
    }
  }
}

class CallSign {
  constructor(value) { this.value = value; }
  compareTo(other) {
    if (this.value === other.value) return 0;
    return this.value < other.value ? -1 : 1;
  }
}

class Collision {
  constructor(a, b, pos) { this.aircraftA = a; this.aircraftB = b; this.position = pos; }
}

class Motion {
  constructor(callSign, posOne, posTwo) {
    this.callSign = callSign;
    this.posOne = posOne;
    this.posTwo = posTwo;
  }
  delta() { return this.posTwo.minus(this.posOne); }
  findIntersection(other) {
    const init1 = this.posOne;
    const init2 = other.posOne;
    const vec1 = this.delta();
    const vec2 = other.delta();
    const radius = PROXIMITY_RADIUS;
    const a = vec2.minus(vec1).squaredMagnitude();
    if (a !== 0.0) {
      const b = 2.0 * init1.minus(init2).dot(vec1.minus(vec2));
      const c = -radius * radius + init2.minus(init1).squaredMagnitude();
      const discr = b * b - 4.0 * a * c;
      if (discr < 0.0) return null;
      const v1 = (-b - Math.sqrt(discr)) / (2.0 * a);
      const v2 = (-b + Math.sqrt(discr)) / (2.0 * a);
      if (v1 <= v2 && ((v1 <= 1.0 && 1.0 <= v2) || (v1 <= 0.0 && 0.0 <= v2) || (0.0 <= v1 && v2 <= 1.0))) {
        const v = v1 <= 0.0 ? 0.0 : v1;
        const r1 = init1.plus(vec1.times(v));
        const r2 = init2.plus(vec2.times(v));
        const result = r1.plus(r2).times(0.5);
        if (result.x >= MIN_X && result.x <= MAX_X && result.y >= MIN_Y && result.y <= MAX_Y && result.z >= MIN_Z && result.z <= MAX_Z) {
          return result;
        }
      }
      return null;
    }
    const dist = init2.minus(init1).magnitude();
    return dist <= radius ? init1.plus(init2).times(0.5) : null;
  }
}

class Aircraft {
  constructor(callSign, position) { this.callSign = callSign; this.position = position; }
}

function isInVoxel(voxel, motion) {
  if (voxel.x > MAX_X || voxel.x < MIN_X || voxel.y > MAX_Y || voxel.y < MIN_Y) return false;
  const init = motion.posOne;
  const fin = motion.posTwo;
  const vS = GOOD_VOXEL_SIZE;
  const r = PROXIMITY_RADIUS / 2.0;
  const vX = voxel.x; const x0 = init.x; const xv = fin.x - init.x;
  const vY = voxel.y; const y0 = init.y; const yv = fin.y - init.y;

  let lowX = xv === 0.0 ? ((vX - r - x0) < 0.0 ? -Infinity : Infinity) : (vX - r - x0) / xv;
  let highX = xv === 0.0 ? ((vX + vS + r - x0) < 0.0 ? -Infinity : Infinity) : (vX + vS + r - x0) / xv;
  if (xv < 0.0) { const t = lowX; lowX = highX; highX = t; }

  let lowY = yv === 0.0 ? ((vY - r - y0) < 0.0 ? -Infinity : Infinity) : (vY - r - y0) / yv;
  let highY = yv === 0.0 ? ((vY + vS + r - y0) < 0.0 ? -Infinity : Infinity) : (vY + vS + r - y0) / yv;
  if (yv < 0.0) { const t = lowY; lowY = highY; highY = t; }

  const xOk = (xv === 0.0 && vX <= x0 + r && x0 - r <= vX + vS) ||
    (lowX <= 1.0 && 1.0 <= highX) || (lowX <= 0.0 && 0.0 <= highX) || (0.0 <= lowX && highX <= 1.0);
  const yOk = (yv === 0.0 && vY <= y0 + r && y0 - r <= vY + vS) ||
    (lowY <= 1.0 && 1.0 <= highY) || (lowY <= 0.0 && 0.0 <= highY) || (0.0 <= lowY && highY <= 1.0);
  const xyOk = xv === 0.0 || yv === 0.0 ||
    (lowY <= highX && highX <= highY) || (lowY <= lowX && lowX <= highY) || (lowX <= lowY && highY <= highX);
  return xOk && yOk && xyOk;
}

function voxelHash(position) {
  let x = GOOD_VOXEL_SIZE * Math.floor(position.x / GOOD_VOXEL_SIZE);
  let y = GOOD_VOXEL_SIZE * Math.floor(position.y / GOOD_VOXEL_SIZE);
  if (position.x < 0.0) x -= GOOD_VOXEL_SIZE;
  if (position.y < 0.0) y -= GOOD_VOXEL_SIZE;
  return new Vector2D(x, y);
}

function putIntoMap(voxelMap, voxel, motion) {
  let existing = voxelMap.get(voxel);
  if (existing === null) {
    existing = [];
    voxelMap.put(voxel, existing);
  }
  existing.push(motion);
}

function recurse(voxelMap, seen, nextVoxel, motion) {
  if (!isInVoxel(nextVoxel, motion)) return;
  if (seen.put(nextVoxel, true) === true) return;
  putIntoMap(voxelMap, nextVoxel, motion);
  recurse(voxelMap, seen, nextVoxel.minus(HORIZONTAL), motion);
  recurse(voxelMap, seen, nextVoxel.plus(HORIZONTAL), motion);
  recurse(voxelMap, seen, nextVoxel.minus(VERTICAL), motion);
  recurse(voxelMap, seen, nextVoxel.plus(VERTICAL), motion);
  recurse(voxelMap, seen, nextVoxel.minus(HORIZONTAL).minus(VERTICAL), motion);
  recurse(voxelMap, seen, nextVoxel.minus(HORIZONTAL).plus(VERTICAL), motion);
  recurse(voxelMap, seen, nextVoxel.plus(HORIZONTAL).minus(VERTICAL), motion);
  recurse(voxelMap, seen, nextVoxel.plus(HORIZONTAL).plus(VERTICAL), motion);
}

function reduceCollisionSet(motions) {
  const voxelMap = new RedBlackTree();
  for (let i = 0; i < motions.length; i += 1) {
    const motion = motions[i];
    recurse(voxelMap, new RedBlackTree(), voxelHash(motion.posOne), motion);
  }
  const result = [];
  voxelMap.forEach((_k, list) => {
    if (list.length > 1) result.push(list);
  });
  return result;
}

class CollisionDetector {
  constructor() { this.state = new RedBlackTree(); }

  handleNewFrame(frame) {
    const motions = [];
    const seen = new RedBlackTree();
    for (let i = 0; i < frame.length; i += 1) {
      const aircraft = frame[i];
      const oldPos = this.state.put(aircraft.callSign, aircraft.position);
      const newPos = aircraft.position;
      seen.put(aircraft.callSign, true);
      motions.push(new Motion(aircraft.callSign, oldPos === null ? newPos : oldPos, newPos));
    }
    const toRemove = [];
    this.state.forEach((key) => {
      if (seen.get(key) !== true) toRemove.push(key);
    });
    for (let i = 0; i < toRemove.length; i += 1) this.state.remove(toRemove[i]);

    const allReduced = reduceCollisionSet(motions);
    const collisions = [];
    for (let r = 0; r < allReduced.length; r += 1) {
      const reduced = allReduced[r];
      for (let i = 0; i < reduced.length; i += 1) {
        const m1 = reduced[i];
        for (let j = i + 1; j < reduced.length; j += 1) {
          const m2 = reduced[j];
          const hit = m1.findIntersection(m2);
          if (hit !== null) collisions.push(new Collision(m1.callSign, m2.callSign, hit));
        }
      }
    }
    return collisions;
  }
}

class Simulator {
  constructor(numAircraft) {
    this.aircraft = [];
    for (let i = 0; i < numAircraft; i += 1) this.aircraft.push(new CallSign(i));
  }
  simulate(time) {
    const frame = [];
    for (let i = 0; i < this.aircraft.length; i += 2) {
      frame.push(new Aircraft(this.aircraft[i], new Vector3D(time, Math.cos(time) * 2.0 + i * 3.0, 10.0)));
      frame.push(new Aircraft(this.aircraft[i + 1], new Vector3D(time, Math.sin(time) * 2.0 + i * 3.0, 10.0)));
    }
    return frame;
  }
}

class CD extends Benchmark {
  innerBenchmarkLoop(numAircraft) {
    const simulator = new Simulator(numAircraft);
    const detector = new CollisionDetector();
    let actual = 0;
    for (let i = 0; i < 200; i += 1) {
      actual += detector.handleNewFrame(simulator.simulate(i / 10.0)).length;
    }
    if (numAircraft === 1000 || numAircraft === 500) return actual === 14484;
    if (numAircraft === 250) return actual === 10830;
    if (numAircraft === 200) return actual === 8655;
    if (numAircraft === 100) return actual === 4305;
    if (numAircraft === 10) return actual === 390;
    if (numAircraft === 2) return actual === 42;
    console.error(`No verification result for ${numAircraft}; got ${actual}`);
    return false;
  }
}

// === AWFY HARNESS ===
runBenchmark('CD', CD, 9, 1, 2, 100);
