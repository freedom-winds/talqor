mod harness;

use harness::Benchmark;
use std::process::ExitCode;

const MIN_X: f64 = 0.0;
const MIN_Y: f64 = 0.0;
const MAX_X: f64 = 1000.0;
const MAX_Y: f64 = 1000.0;
const MIN_Z: f64 = 0.0;
const MAX_Z: f64 = 10.0;
const PROXIMITY_RADIUS: f64 = 1.0;
const GOOD_VOXEL_SIZE: f64 = PROXIMITY_RADIUS * 2.0;

fn compare_numbers(a: f64, b: f64) -> i32 {
    if a == b {
        return 0;
    }
    if a < b {
        return -1;
    }
    if a > b {
        return 1;
    }
    if a == a {
        1
    } else {
        -1
    }
}

trait OrderedKey: Copy {
    fn compare_to(&self, other: &Self) -> i32;
}

#[derive(Clone, Copy)]
struct Vector2D {
    x: f64,
    y: f64,
}

impl Vector2D {
    fn plus(self, other: Self) -> Self {
        Self {
            x: self.x + other.x,
            y: self.y + other.y,
        }
    }

    fn minus(self, other: Self) -> Self {
        Self {
            x: self.x - other.x,
            y: self.y - other.y,
        }
    }
}

impl OrderedKey for Vector2D {
    fn compare_to(&self, other: &Self) -> i32 {
        let res = compare_numbers(self.x, other.x);
        if res != 0 {
            res
        } else {
            compare_numbers(self.y, other.y)
        }
    }
}

#[derive(Clone, Copy)]
struct Vector3D {
    x: f64,
    y: f64,
    z: f64,
}

impl Vector3D {
    fn plus(self, other: Self) -> Self {
        Self {
            x: self.x + other.x,
            y: self.y + other.y,
            z: self.z + other.z,
        }
    }

    fn minus(self, other: Self) -> Self {
        Self {
            x: self.x - other.x,
            y: self.y - other.y,
            z: self.z - other.z,
        }
    }

    fn dot(self, other: Self) -> f64 {
        self.x * other.x + self.y * other.y + self.z * other.z
    }

    fn squared_magnitude(self) -> f64 {
        self.dot(self)
    }

    fn magnitude(self) -> f64 {
        self.squared_magnitude().sqrt()
    }

    fn times(self, amount: f64) -> Self {
        Self {
            x: self.x * amount,
            y: self.y * amount,
            z: self.z * amount,
        }
    }
}

const HORIZONTAL: Vector2D = Vector2D {
    x: GOOD_VOXEL_SIZE,
    y: 0.0,
};
const VERTICAL: Vector2D = Vector2D {
    x: 0.0,
    y: GOOD_VOXEL_SIZE,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Red,
    Black,
}

const NONE: usize = usize::MAX;

struct Node<K, V> {
    key: K,
    value: V,
    left: usize,
    right: usize,
    parent: usize,
    color: Color,
}

struct RedBlackTree<K: OrderedKey, V: Copy> {
    nodes: Vec<Node<K, V>>,
    free_list: Vec<usize>,
    root: usize,
}

impl<K: OrderedKey, V: Copy> RedBlackTree<K, V> {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            free_list: Vec::new(),
            root: NONE,
        }
    }

    fn alloc_node(&mut self, key: K, value: V) -> usize {
        if let Some(id) = self.free_list.pop() {
            self.nodes[id] = Node {
                key,
                value,
                left: NONE,
                right: NONE,
                parent: NONE,
                color: Color::Red,
            };
            id
        } else {
            let id = self.nodes.len();
            self.nodes.push(Node {
                key,
                value,
                left: NONE,
                right: NONE,
                parent: NONE,
                color: Color::Red,
            });
            id
        }
    }

    fn tree_minimum(&self, mut current: usize) -> usize {
        while self.nodes[current].left != NONE {
            current = self.nodes[current].left;
        }
        current
    }

    fn successor(&self, mut x: usize) -> usize {
        if self.nodes[x].right != NONE {
            return self.tree_minimum(self.nodes[x].right);
        }
        let mut y = self.nodes[x].parent;
        while y != NONE && x == self.nodes[y].right {
            x = y;
            y = self.nodes[y].parent;
        }
        y
    }

    fn find_node(&self, key: &K) -> usize {
        let mut current = self.root;
        while current != NONE {
            let cmp = key.compare_to(&self.nodes[current].key);
            if cmp == 0 {
                return current;
            }
            current = if cmp < 0 {
                self.nodes[current].left
            } else {
                self.nodes[current].right
            };
        }
        NONE
    }

    fn tree_insert(&mut self, key: K, value: V) -> (bool, usize, Option<V>) {
        let mut y = NONE;
        let mut x = self.root;
        while x != NONE {
            y = x;
            let cmp = key.compare_to(&self.nodes[x].key);
            if cmp < 0 {
                x = self.nodes[x].left;
            } else if cmp > 0 {
                x = self.nodes[x].right;
            } else {
                let old_val = self.nodes[x].value;
                self.nodes[x].value = value;
                return (false, NONE, Some(old_val));
            }
        }
        let z = self.alloc_node(key, value);
        self.nodes[z].parent = y;
        if y == NONE {
            self.root = z;
        } else if key.compare_to(&self.nodes[y].key) < 0 {
            self.nodes[y].left = z;
        } else {
            self.nodes[y].right = z;
        }
        (true, z, None)
    }

    fn left_rotate(&mut self, x: usize) {
        let y = self.nodes[x].right;
        self.nodes[x].right = self.nodes[y].left;
        if self.nodes[y].left != NONE {
            let yl = self.nodes[y].left;
            self.nodes[yl].parent = x;
        }
        let xp = self.nodes[x].parent;
        self.nodes[y].parent = xp;
        if xp == NONE {
            self.root = y;
        } else if x == self.nodes[xp].left {
            self.nodes[xp].left = y;
        } else {
            self.nodes[xp].right = y;
        }
        self.nodes[y].left = x;
        self.nodes[x].parent = y;
    }

    fn right_rotate(&mut self, y: usize) {
        let x = self.nodes[y].left;
        self.nodes[y].left = self.nodes[x].right;
        if self.nodes[x].right != NONE {
            let xr = self.nodes[x].right;
            self.nodes[xr].parent = y;
        }
        let yp = self.nodes[y].parent;
        self.nodes[x].parent = yp;
        if yp == NONE {
            self.root = x;
        } else if y == self.nodes[yp].left {
            self.nodes[yp].left = x;
        } else {
            self.nodes[yp].right = x;
        }
        self.nodes[x].right = y;
        self.nodes[y].parent = x;
    }

    fn is_black(&self, n: usize) -> bool {
        n == NONE || self.nodes[n].color == Color::Black
    }

    fn remove_fixup(&mut self, mut x: usize, mut x_parent: usize) {
        while x != self.root && self.is_black(x) {
            if x == self.nodes[x_parent].left {
                let mut w = self.nodes[x_parent].right;
                if self.nodes[w].color == Color::Red {
                    self.nodes[w].color = Color::Black;
                    self.nodes[x_parent].color = Color::Red;
                    self.left_rotate(x_parent);
                    w = self.nodes[x_parent].right;
                }
                if self.is_black(self.nodes[w].left) && self.is_black(self.nodes[w].right) {
                    self.nodes[w].color = Color::Red;
                    x = x_parent;
                    x_parent = self.nodes[x].parent;
                } else {
                    if self.is_black(self.nodes[w].right) {
                        let wl = self.nodes[w].left;
                        self.nodes[wl].color = Color::Black;
                        self.nodes[w].color = Color::Red;
                        self.right_rotate(w);
                        w = self.nodes[x_parent].right;
                    }
                    self.nodes[w].color = self.nodes[x_parent].color;
                    self.nodes[x_parent].color = Color::Black;
                    let wr = self.nodes[w].right;
                    if wr != NONE {
                        self.nodes[wr].color = Color::Black;
                    }
                    self.left_rotate(x_parent);
                    x = self.root;
                    x_parent = self.nodes[x].parent;
                }
            } else {
                let mut w = self.nodes[x_parent].left;
                if self.nodes[w].color == Color::Red {
                    self.nodes[w].color = Color::Black;
                    self.nodes[x_parent].color = Color::Red;
                    self.right_rotate(x_parent);
                    w = self.nodes[x_parent].left;
                }
                if self.is_black(self.nodes[w].right) && self.is_black(self.nodes[w].left) {
                    self.nodes[w].color = Color::Red;
                    x = x_parent;
                    x_parent = self.nodes[x].parent;
                } else {
                    if self.is_black(self.nodes[w].left) {
                        let wr = self.nodes[w].right;
                        self.nodes[wr].color = Color::Black;
                        self.nodes[w].color = Color::Red;
                        self.left_rotate(w);
                        w = self.nodes[x_parent].left;
                    }
                    self.nodes[w].color = self.nodes[x_parent].color;
                    self.nodes[x_parent].color = Color::Black;
                    let wl = self.nodes[w].left;
                    if wl != NONE {
                        self.nodes[wl].color = Color::Black;
                    }
                    self.right_rotate(x_parent);
                    x = self.root;
                    x_parent = self.nodes[x].parent;
                }
            }
        }
        if x != NONE {
            self.nodes[x].color = Color::Black;
        }
    }

    fn put(&mut self, key: K, value: V) -> Option<V> {
        let (is_new, new_node, old_value) = self.tree_insert(key, value);
        if !is_new {
            return old_value;
        }
        let mut x = new_node;
        while x != self.root && self.nodes[self.nodes[x].parent].color == Color::Red {
            let p = self.nodes[x].parent;
            let gp = self.nodes[p].parent;
            if p == self.nodes[gp].left {
                let y = self.nodes[gp].right;
                if y != NONE && self.nodes[y].color == Color::Red {
                    self.nodes[p].color = Color::Black;
                    self.nodes[y].color = Color::Black;
                    self.nodes[gp].color = Color::Red;
                    x = gp;
                } else {
                    if x == self.nodes[p].right {
                        x = p;
                        self.left_rotate(x);
                    }
                    let p2 = self.nodes[x].parent;
                    let gp2 = self.nodes[p2].parent;
                    self.nodes[p2].color = Color::Black;
                    self.nodes[gp2].color = Color::Red;
                    self.right_rotate(gp2);
                }
            } else {
                let y = self.nodes[gp].left;
                if y != NONE && self.nodes[y].color == Color::Red {
                    self.nodes[p].color = Color::Black;
                    self.nodes[y].color = Color::Black;
                    self.nodes[gp].color = Color::Red;
                    x = gp;
                } else {
                    if x == self.nodes[p].left {
                        x = p;
                        self.right_rotate(x);
                    }
                    let p2 = self.nodes[x].parent;
                    let gp2 = self.nodes[p2].parent;
                    self.nodes[p2].color = Color::Black;
                    self.nodes[gp2].color = Color::Red;
                    self.left_rotate(gp2);
                }
            }
        }
        let root = self.root;
        self.nodes[root].color = Color::Black;
        None
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        let z = self.find_node(key);
        if z == NONE {
            return None;
        }
        let y = if self.nodes[z].left == NONE || self.nodes[z].right == NONE {
            z
        } else {
            self.successor(z)
        };
        let x = if self.nodes[y].left != NONE {
            self.nodes[y].left
        } else {
            self.nodes[y].right
        };
        let yp = self.nodes[y].parent;
        if x != NONE {
            self.nodes[x].parent = yp;
        }
        let x_parent = yp;
        if yp == NONE {
            self.root = x;
        } else if y == self.nodes[yp].left {
            self.nodes[yp].left = x;
        } else {
            self.nodes[yp].right = x;
        }
        if y != z {
            if self.nodes[y].color == Color::Black {
                self.remove_fixup(x, x_parent);
            }
            let zp = self.nodes[z].parent;
            let zc = self.nodes[z].color;
            let zl = self.nodes[z].left;
            let zr = self.nodes[z].right;
            self.nodes[y].parent = zp;
            self.nodes[y].color = zc;
            self.nodes[y].left = zl;
            self.nodes[y].right = zr;
            if zl != NONE {
                self.nodes[zl].parent = y;
            }
            if zr != NONE {
                self.nodes[zr].parent = y;
            }
            if zp != NONE {
                if self.nodes[zp].left == z {
                    self.nodes[zp].left = y;
                } else {
                    self.nodes[zp].right = y;
                }
            } else {
                self.root = y;
            }
        } else if self.nodes[y].color == Color::Black {
            self.remove_fixup(x, x_parent);
        }
        let removed = self.nodes[z].value;
        self.free_list.push(z);
        Some(removed)
    }

    fn get(&self, key: &K) -> Option<V> {
        let n = self.find_node(key);
        if n == NONE {
            None
        } else {
            Some(self.nodes[n].value)
        }
    }

    fn for_each<F: FnMut(K, V)>(&self, mut f: F) {
        if self.root == NONE {
            return;
        }
        let mut current = self.tree_minimum(self.root);
        while current != NONE {
            f(self.nodes[current].key, self.nodes[current].value);
            current = self.successor(current);
        }
    }
}

#[derive(Clone, Copy)]
struct CallSign(i32);

impl OrderedKey for CallSign {
    fn compare_to(&self, other: &Self) -> i32 {
        if self.0 == other.0 {
            0
        } else if self.0 < other.0 {
            -1
        } else {
            1
        }
    }
}

#[derive(Clone, Copy)]
struct Collision {
    #[allow(dead_code)]
    aircraft_a: CallSign,
    #[allow(dead_code)]
    aircraft_b: CallSign,
    #[allow(dead_code)]
    position: Vector3D,
}

#[derive(Clone, Copy)]
struct Motion {
    call_sign: CallSign,
    pos_one: Vector3D,
    pos_two: Vector3D,
}

impl Motion {
    fn delta(&self) -> Vector3D {
        self.pos_two.minus(self.pos_one)
    }

    fn find_intersection(&self, other: &Self) -> Option<Vector3D> {
        let init1 = self.pos_one;
        let init2 = other.pos_one;
        let vec1 = self.delta();
        let vec2 = other.delta();
        let radius = PROXIMITY_RADIUS;

        let a = vec2.minus(vec1).squared_magnitude();
        if a != 0.0 {
            let b = 2.0 * init1.minus(init2).dot(vec1.minus(vec2));
            let c = -radius * radius + init2.minus(init1).squared_magnitude();
            let discr = b * b - 4.0 * a * c;
            if discr < 0.0 {
                return None;
            }
            let sqrt_d = discr.sqrt();
            let v1 = (-b - sqrt_d) / (2.0 * a);
            let v2 = (-b + sqrt_d) / (2.0 * a);
            if v1 <= v2
                && ((v1 <= 1.0 && 1.0 <= v2)
                    || (v1 <= 0.0 && 0.0 <= v2)
                    || (0.0 <= v1 && v2 <= 1.0))
            {
                let v = if v1 <= 0.0 { 0.0 } else { v1 };
                let result1 = init1.plus(vec1.times(v));
                let result2 = init2.plus(vec2.times(v));
                let result = result1.plus(result2).times(0.5);
                if result.x >= MIN_X
                    && result.x <= MAX_X
                    && result.y >= MIN_Y
                    && result.y <= MAX_Y
                    && result.z >= MIN_Z
                    && result.z <= MAX_Z
                {
                    return Some(result);
                }
            }
            return None;
        }

        let dist = init2.minus(init1).magnitude();
        if dist <= radius {
            Some(init1.plus(init2).times(0.5))
        } else {
            None
        }
    }
}

#[derive(Clone, Copy)]
struct Aircraft {
    call_sign: CallSign,
    position: Vector3D,
}

fn is_in_voxel(voxel: Vector2D, motion: &Motion) -> bool {
    if voxel.x > MAX_X || voxel.x < MIN_X || voxel.y > MAX_Y || voxel.y < MIN_Y {
        return false;
    }
    let init = motion.pos_one;
    let fin = motion.pos_two;
    let v_s = GOOD_VOXEL_SIZE;
    let r = PROXIMITY_RADIUS / 2.0;
    let inf_pos = f64::INFINITY;
    let inf_neg = -inf_pos;

    let v_x = voxel.x;
    let x0 = init.x;
    let xv = fin.x - init.x;

    let v_y = voxel.y;
    let y0 = init.y;
    let yv = fin.y - init.y;

    let mut low_x = if xv == 0.0 {
        if (v_x - r - x0) < 0.0 {
            inf_neg
        } else {
            inf_pos
        }
    } else {
        (v_x - r - x0) / xv
    };
    let mut high_x = if xv == 0.0 {
        if (v_x + v_s + r - x0) < 0.0 {
            inf_neg
        } else {
            inf_pos
        }
    } else {
        (v_x + v_s + r - x0) / xv
    };
    if xv < 0.0 {
        std::mem::swap(&mut low_x, &mut high_x);
    }

    let mut low_y = if yv == 0.0 {
        if (v_y - r - y0) < 0.0 {
            inf_neg
        } else {
            inf_pos
        }
    } else {
        (v_y - r - y0) / yv
    };
    let mut high_y = if yv == 0.0 {
        if (v_y + v_s + r - y0) < 0.0 {
            inf_neg
        } else {
            inf_pos
        }
    } else {
        (v_y + v_s + r - y0) / yv
    };
    if yv < 0.0 {
        std::mem::swap(&mut low_y, &mut high_y);
    }

    let x_ok = (xv == 0.0 && v_x <= x0 + r && x0 - r <= v_x + v_s)
        || (low_x <= 1.0 && 1.0 <= high_x)
        || (low_x <= 0.0 && 0.0 <= high_x)
        || (0.0 <= low_x && high_x <= 1.0);
    let y_ok = (yv == 0.0 && v_y <= y0 + r && y0 - r <= v_y + v_s)
        || (low_y <= 1.0 && 1.0 <= high_y)
        || (low_y <= 0.0 && 0.0 <= high_y)
        || (0.0 <= low_y && high_y <= 1.0);
    let xy_ok = xv == 0.0
        || yv == 0.0
        || (low_y <= high_x && high_x <= high_y)
        || (low_y <= low_x && low_x <= high_y)
        || (low_x <= low_y && high_y <= high_x);
    x_ok && y_ok && xy_ok
}

fn voxel_hash(position: Vector3D) -> Vector2D {
    let x_div = (position.x / GOOD_VOXEL_SIZE).floor();
    let y_div = (position.y / GOOD_VOXEL_SIZE).floor();
    let mut x = GOOD_VOXEL_SIZE * x_div;
    let mut y = GOOD_VOXEL_SIZE * y_div;
    if position.x < 0.0 {
        x -= GOOD_VOXEL_SIZE;
    }
    if position.y < 0.0 {
        y -= GOOD_VOXEL_SIZE;
    }
    Vector2D { x, y }
}

type VoxelMap = RedBlackTree<Vector2D, usize>;

fn put_into_map(
    voxel_map: &mut VoxelMap,
    buckets: &mut Vec<Vec<Motion>>,
    voxel: Vector2D,
    motion: Motion,
) {
    match voxel_map.get(&voxel) {
        None => {
            let idx = buckets.len();
            buckets.push(vec![motion]);
            voxel_map.put(voxel, idx);
        }
        Some(idx) => buckets[idx].push(motion),
    }
}

fn recurse(
    voxel_map: &mut VoxelMap,
    buckets: &mut Vec<Vec<Motion>>,
    seen: &mut RedBlackTree<Vector2D, bool>,
    next_voxel: Vector2D,
    motion: Motion,
) {
    if !is_in_voxel(next_voxel, &motion) {
        return;
    }
    if seen.put(next_voxel, true).unwrap_or(false) {
        return;
    }
    put_into_map(voxel_map, buckets, next_voxel, motion);
    recurse(voxel_map, buckets, seen, next_voxel.minus(HORIZONTAL), motion);
    recurse(voxel_map, buckets, seen, next_voxel.plus(HORIZONTAL), motion);
    recurse(voxel_map, buckets, seen, next_voxel.minus(VERTICAL), motion);
    recurse(voxel_map, buckets, seen, next_voxel.plus(VERTICAL), motion);
    recurse(
        voxel_map,
        buckets,
        seen,
        next_voxel.minus(HORIZONTAL).minus(VERTICAL),
        motion,
    );
    recurse(
        voxel_map,
        buckets,
        seen,
        next_voxel.minus(HORIZONTAL).plus(VERTICAL),
        motion,
    );
    recurse(
        voxel_map,
        buckets,
        seen,
        next_voxel.plus(HORIZONTAL).minus(VERTICAL),
        motion,
    );
    recurse(
        voxel_map,
        buckets,
        seen,
        next_voxel.plus(HORIZONTAL).plus(VERTICAL),
        motion,
    );
}

fn reduce_collision_set(motions: &[Motion], buckets: &mut Vec<Vec<Motion>>) -> Vec<usize> {
    let mut voxel_map = VoxelMap::new();
    for &motion in motions {
        let mut seen = RedBlackTree::new();
        recurse(
            &mut voxel_map,
            buckets,
            &mut seen,
            voxel_hash(motion.pos_one),
            motion,
        );
    }
    let mut result = Vec::new();
    voxel_map.for_each(|_, idx| {
        if buckets[idx].len() > 1 {
            result.push(idx);
        }
    });
    result
}

struct CollisionDetector {
    state: RedBlackTree<CallSign, Vector3D>,
}

impl CollisionDetector {
    fn new() -> Self {
        Self {
            state: RedBlackTree::new(),
        }
    }

    fn handle_new_frame(&mut self, frame: &[Aircraft]) -> Vec<Collision> {
        let mut motions = Vec::with_capacity(frame.len());
        let mut seen = RedBlackTree::new();

        for aircraft in frame {
            let old_pos = self.state.put(aircraft.call_sign, aircraft.position);
            let new_pos = aircraft.position;
            seen.put(aircraft.call_sign, true);
            motions.push(Motion {
                call_sign: aircraft.call_sign,
                pos_one: old_pos.unwrap_or(new_pos),
                pos_two: new_pos,
            });
        }

        let mut to_remove = Vec::new();
        self.state.for_each(|key, _| {
            if !seen.get(&key).unwrap_or(false) {
                to_remove.push(key);
            }
        });
        for key in &to_remove {
            self.state.remove(key);
        }

        let mut buckets = Vec::new();
        let all_reduced = reduce_collision_set(&motions, &mut buckets);
        let mut collisions = Vec::new();
        for bucket_idx in all_reduced {
            let reduced = &buckets[bucket_idx];
            for i in 0..reduced.len() {
                let m1 = reduced[i];
                for m2 in &reduced[(i + 1)..] {
                    if let Some(hit) = m1.find_intersection(m2) {
                        collisions.push(Collision {
                            aircraft_a: m1.call_sign,
                            aircraft_b: m2.call_sign,
                            position: hit,
                        });
                    }
                }
            }
        }
        collisions
    }
}

struct Simulator {
    aircraft: Vec<CallSign>,
}

impl Simulator {
    fn new(num_aircraft: i32) -> Self {
        let mut aircraft = Vec::with_capacity(num_aircraft as usize);
        for i in 0..num_aircraft {
            aircraft.push(CallSign(i));
        }
        Self { aircraft }
    }

    fn simulate(&self, time: f64) -> Vec<Aircraft> {
        let mut frame = Vec::with_capacity(self.aircraft.len());
        let mut i = 0;
        while i < self.aircraft.len() {
            let offset = (i as f64) * 3.0;
            frame.push(Aircraft {
                call_sign: self.aircraft[i],
                position: Vector3D {
                    x: time,
                    y: time.cos() * 2.0 + offset,
                    z: 10.0,
                },
            });
            frame.push(Aircraft {
                call_sign: self.aircraft[i + 1],
                position: Vector3D {
                    x: time,
                    y: time.sin() * 2.0 + offset,
                    z: 10.0,
                },
            });
            i += 2;
        }
        frame
    }
}

fn run_cd(num_aircraft: i32) -> i32 {
    const NUM_FRAMES: i32 = 200;
    let simulator = Simulator::new(num_aircraft);
    let mut detector = CollisionDetector::new();
    let mut actual_collisions = 0;
    for i in 0..NUM_FRAMES {
        let time = (i as f64) / 10.0;
        let frame = simulator.simulate(time);
        actual_collisions += detector.handle_new_frame(&frame).len() as i32;
    }
    actual_collisions
}

struct CD;

impl CD {
    fn verify_collisions(actual: i32, num_aircraft: i32) -> bool {
        match num_aircraft {
            1000 | 500 => actual == 14484,
            250 => actual == 10830,
            200 => actual == 8655,
            100 => actual == 4305,
            10 => actual == 390,
            2 => actual == 42,
            _ => {
                eprintln!(
                    "No verification result for {} found; got {}",
                    num_aircraft, actual
                );
                false
            }
        }
    }
}

impl Benchmark for CD {
    type Output = ();

    fn benchmark(&mut self) {}
    fn verify_result(&self, _: ()) -> bool {
        false
    }

    fn inner_benchmark_loop(&mut self, num_aircraft: i32) -> bool {
        Self::verify_collisions(run_cd(num_aircraft), num_aircraft)
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("CD", CD, 9, 1, 2, 100)
}
