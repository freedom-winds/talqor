mod harness;

use harness::Benchmark;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::{Rc, Weak};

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

type NodeRef<K, V> = Rc<RefCell<Node<K, V>>>;
type NodeWeak<K, V> = Weak<RefCell<Node<K, V>>>;

struct Node<K, V> {
    key: K,
    value: V,
    left: Option<NodeRef<K, V>>,
    right: Option<NodeRef<K, V>>,
    parent: Option<NodeWeak<K, V>>,
    color: Color,
}

impl<K, V> Node<K, V> {
    fn new(key: K, value: V) -> NodeRef<K, V> {
        Rc::new(RefCell::new(Self {
            key,
            value,
            left: None,
            right: None,
            parent: None,
            color: Color::Red,
        }))
    }
}

fn opt_eq<K, V>(a: &Option<NodeRef<K, V>>, b: &Option<NodeRef<K, V>>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => Rc::ptr_eq(x, y),
        (None, None) => true,
        _ => false,
    }
}

fn n_left<K, V>(n: &NodeRef<K, V>) -> Option<NodeRef<K, V>> {
    n.borrow().left.clone()
}

fn n_right<K, V>(n: &NodeRef<K, V>) -> Option<NodeRef<K, V>> {
    n.borrow().right.clone()
}

fn n_parent<K, V>(n: &NodeRef<K, V>) -> Option<NodeRef<K, V>> {
    n.borrow().parent.as_ref().and_then(Weak::upgrade)
}

fn n_color<K, V>(n: &NodeRef<K, V>) -> Color {
    n.borrow().color
}

fn n_is_black<K, V>(n: &Option<NodeRef<K, V>>) -> bool {
    match n {
        None => true,
        Some(node) => node.borrow().color == Color::Black,
    }
}

fn n_set_color<K, V>(n: &NodeRef<K, V>, color: Color) {
    n.borrow_mut().color = color;
}

fn n_set_parent<K, V>(n: &NodeRef<K, V>, parent: &Option<NodeRef<K, V>>) {
    n.borrow_mut().parent = parent.as_ref().map(Rc::downgrade);
}

struct RedBlackTree<K: OrderedKey, V: Clone> {
    root: Option<NodeRef<K, V>>,
}

impl<K: OrderedKey, V: Clone> Drop for RedBlackTree<K, V> {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        if let Some(root) = self.root.take() {
            stack.push(root);
        }
        while let Some(node) = stack.pop() {
            let (left, right) = {
                let mut nb = node.borrow_mut();
                (nb.left.take(), nb.right.take())
            };
            if let Some(l) = left {
                stack.push(l);
            }
            if let Some(r) = right {
                stack.push(r);
            }
        }
    }
}

impl<K: OrderedKey, V: Clone> RedBlackTree<K, V> {
    fn new() -> Self {
        Self { root: None }
    }

    fn tree_minimum(mut current: NodeRef<K, V>) -> NodeRef<K, V> {
        while let Some(left) = n_left(&current) {
            current = left;
        }
        current
    }

    fn successor(mut x: NodeRef<K, V>) -> Option<NodeRef<K, V>> {
        if let Some(right) = n_right(&x) {
            return Some(Self::tree_minimum(right));
        }
        let mut y = n_parent(&x);
        while let Some(ref yp) = y {
            if !opt_eq(&Some(x.clone()), &n_right(yp)) {
                break;
            }
            x = yp.clone();
            y = n_parent(&x);
        }
        y
    }

    fn find_node(&self, key: &K) -> Option<NodeRef<K, V>> {
        let mut current = self.root.clone();
        while let Some(node) = current {
            let (cmp, left, right) = {
                let nb = node.borrow();
                (key.compare_to(&nb.key), nb.left.clone(), nb.right.clone())
            };
            if cmp == 0 {
                return Some(node);
            }
            current = if cmp < 0 { left } else { right };
        }
        None
    }

    fn tree_insert(&mut self, key: K, value: V) -> (bool, Option<NodeRef<K, V>>, Option<V>) {
        let mut y: Option<NodeRef<K, V>> = None;
        let mut x = self.root.clone();
        while let Some(node) = x {
            y = Some(node.clone());
            let (cmp, left, right) = {
                let nb = node.borrow();
                (key.compare_to(&nb.key), nb.left.clone(), nb.right.clone())
            };
            if cmp < 0 {
                x = left;
            } else if cmp > 0 {
                x = right;
            } else {
                let mut nb = node.borrow_mut();
                let old_val = nb.value.clone();
                nb.value = value;
                return (false, None, Some(old_val));
            }
        }
        let z = Node::new(key, value);
        n_set_parent(&z, &y);
        match y {
            None => self.root = Some(z.clone()),
            Some(ref yp) => {
                let cmp = key.compare_to(&yp.borrow().key);
                if cmp < 0 {
                    yp.borrow_mut().left = Some(z.clone());
                } else {
                    yp.borrow_mut().right = Some(z.clone());
                }
            }
        }
        (true, Some(z), None)
    }

    fn left_rotate(&mut self, x: &NodeRef<K, V>) {
        let y = n_right(x).expect("left_rotate right child");
        let y_left = n_left(&y);
        x.borrow_mut().right = y_left.clone();
        if let Some(ref yl) = y_left {
            n_set_parent(yl, &Some(x.clone()));
        }
        let xp = n_parent(x);
        n_set_parent(&y, &xp);
        match xp {
            None => self.root = Some(y.clone()),
            Some(ref xp_node) => {
                if opt_eq(&Some(x.clone()), &n_left(xp_node)) {
                    xp_node.borrow_mut().left = Some(y.clone());
                } else {
                    xp_node.borrow_mut().right = Some(y.clone());
                }
            }
        }
        y.borrow_mut().left = Some(x.clone());
        n_set_parent(x, &Some(y));
    }

    fn right_rotate(&mut self, y: &NodeRef<K, V>) {
        let x = n_left(y).expect("right_rotate left child");
        let x_right = n_right(&x);
        y.borrow_mut().left = x_right.clone();
        if let Some(ref xr) = x_right {
            n_set_parent(xr, &Some(y.clone()));
        }
        let yp = n_parent(y);
        n_set_parent(&x, &yp);
        match yp {
            None => self.root = Some(x.clone()),
            Some(ref yp_node) => {
                if opt_eq(&Some(y.clone()), &n_left(yp_node)) {
                    yp_node.borrow_mut().left = Some(x.clone());
                } else {
                    yp_node.borrow_mut().right = Some(x.clone());
                }
            }
        }
        x.borrow_mut().right = Some(y.clone());
        n_set_parent(y, &Some(x));
    }

    fn remove_fixup(&mut self, mut x: Option<NodeRef<K, V>>, mut x_parent: Option<NodeRef<K, V>>) {
        while !opt_eq(&x, &self.root) && n_is_black(&x) {
            let xp = x_parent.clone().expect("remove_fixup parent");
            if opt_eq(&x, &n_left(&xp)) {
                let mut w = n_right(&xp).expect("remove_fixup right sibling");
                if n_color(&w) == Color::Red {
                    n_set_color(&w, Color::Black);
                    n_set_color(&xp, Color::Red);
                    self.left_rotate(&xp);
                    w = n_right(&xp).expect("remove_fixup rotated sibling");
                }
                if n_is_black(&n_left(&w)) && n_is_black(&n_right(&w)) {
                    n_set_color(&w, Color::Red);
                    x = Some(xp.clone());
                    x_parent = n_parent(&xp);
                } else {
                    if n_is_black(&n_right(&w)) {
                        let wl = n_left(&w).expect("remove_fixup w.left");
                        n_set_color(&wl, Color::Black);
                        n_set_color(&w, Color::Red);
                        self.right_rotate(&w);
                        w = n_right(&xp).expect("remove_fixup w after rotate");
                    }
                    n_set_color(&w, n_color(&xp));
                    n_set_color(&xp, Color::Black);
                    if let Some(wr) = n_right(&w) {
                        n_set_color(&wr, Color::Black);
                    }
                    self.left_rotate(&xp);
                    x = self.root.clone();
                    x_parent = x.as_ref().and_then(n_parent);
                }
            } else {
                let mut w = n_left(&xp).expect("remove_fixup left sibling");
                if n_color(&w) == Color::Red {
                    n_set_color(&w, Color::Black);
                    n_set_color(&xp, Color::Red);
                    self.right_rotate(&xp);
                    w = n_left(&xp).expect("remove_fixup rotated sibling");
                }
                if n_is_black(&n_right(&w)) && n_is_black(&n_left(&w)) {
                    n_set_color(&w, Color::Red);
                    x = Some(xp.clone());
                    x_parent = n_parent(&xp);
                } else {
                    if n_is_black(&n_left(&w)) {
                        let wr = n_right(&w).expect("remove_fixup w.right");
                        n_set_color(&wr, Color::Black);
                        n_set_color(&w, Color::Red);
                        self.left_rotate(&w);
                        w = n_left(&xp).expect("remove_fixup w after rotate");
                    }
                    n_set_color(&w, n_color(&xp));
                    n_set_color(&xp, Color::Black);
                    if let Some(wl) = n_left(&w) {
                        n_set_color(&wl, Color::Black);
                    }
                    self.right_rotate(&xp);
                    x = self.root.clone();
                    x_parent = x.as_ref().and_then(n_parent);
                }
            }
        }
        if let Some(node) = x {
            n_set_color(&node, Color::Black);
        }
    }

    fn put(&mut self, key: K, value: V) -> Option<V> {
        let (is_new, new_node, old_value) = self.tree_insert(key, value);
        if !is_new {
            return old_value;
        }
        let mut x = new_node.unwrap();
        while !opt_eq(&Some(x.clone()), &self.root) {
            let p = n_parent(&x).expect("put parent");
            if n_color(&p) != Color::Red {
                break;
            }
            let gp = n_parent(&p).expect("put grandparent");
            if opt_eq(&Some(p.clone()), &n_left(&gp)) {
                let y = n_right(&gp);
                if y.is_some() && !n_is_black(&y) {
                    n_set_color(&p, Color::Black);
                    n_set_color(y.as_ref().unwrap(), Color::Black);
                    n_set_color(&gp, Color::Red);
                    x = gp;
                } else {
                    if opt_eq(&Some(x.clone()), &n_right(&p)) {
                        x = p;
                        self.left_rotate(&x);
                    }
                    let p2 = n_parent(&x).expect("put p2");
                    let gp2 = n_parent(&p2).expect("put gp2");
                    n_set_color(&p2, Color::Black);
                    n_set_color(&gp2, Color::Red);
                    self.right_rotate(&gp2);
                }
            } else {
                let y = n_left(&gp);
                if y.is_some() && !n_is_black(&y) {
                    n_set_color(&p, Color::Black);
                    n_set_color(y.as_ref().unwrap(), Color::Black);
                    n_set_color(&gp, Color::Red);
                    x = gp;
                } else {
                    if opt_eq(&Some(x.clone()), &n_left(&p)) {
                        x = p;
                        self.right_rotate(&x);
                    }
                    let p2 = n_parent(&x).expect("put p2");
                    let gp2 = n_parent(&p2).expect("put gp2");
                    n_set_color(&p2, Color::Black);
                    n_set_color(&gp2, Color::Red);
                    self.left_rotate(&gp2);
                }
            }
        }
        if let Some(ref root) = self.root {
            n_set_color(root, Color::Black);
        }
        None
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        let z = self.find_node(key)?;
        let y = if n_left(&z).is_none() || n_right(&z).is_none() {
            z.clone()
        } else {
            Self::successor(z.clone()).expect("successor")
        };
        let x = if n_left(&y).is_some() {
            n_left(&y)
        } else {
            n_right(&y)
        };
        let yp = n_parent(&y);
        if let Some(ref x_node) = x {
            n_set_parent(x_node, &yp);
        }
        let x_parent = yp.clone();
        match yp {
            None => self.root = x.clone(),
            Some(ref yp_node) => {
                if opt_eq(&Some(y.clone()), &n_left(yp_node)) {
                    yp_node.borrow_mut().left = x.clone();
                } else {
                    yp_node.borrow_mut().right = x.clone();
                }
            }
        }
        if !Rc::ptr_eq(&y, &z) {
            if n_color(&y) == Color::Black {
                self.remove_fixup(x, x_parent);
            }
            let (zp, zc, zl, zr) = {
                let zb = z.borrow();
                (
                    zb.parent.as_ref().and_then(Weak::upgrade),
                    zb.color,
                    zb.left.clone(),
                    zb.right.clone(),
                )
            };
            {
                let mut yb = y.borrow_mut();
                yb.parent = zp.as_ref().map(Rc::downgrade);
                yb.color = zc;
                yb.left = zl.clone();
                yb.right = zr.clone();
            }
            if let Some(ref l) = zl {
                n_set_parent(l, &Some(y.clone()));
            }
            if let Some(ref r) = zr {
                n_set_parent(r, &Some(y.clone()));
            }
            match zp {
                Some(ref zp_node) => {
                    if opt_eq(&Some(z.clone()), &n_left(zp_node)) {
                        zp_node.borrow_mut().left = Some(y);
                    } else {
                        zp_node.borrow_mut().right = Some(y);
                    }
                }
                None => self.root = Some(y),
            }
        } else if n_color(&y) == Color::Black {
            self.remove_fixup(x, x_parent);
        }
        let removed = z.borrow().value.clone();
        Some(removed)
    }

    fn get(&self, key: &K) -> Option<V> {
        self.find_node(key).map(|n| n.borrow().value.clone())
    }

    fn for_each<F: FnMut(K, V)>(&self, mut f: F) {
        let Some(root) = self.root.clone() else {
            return;
        };
        let mut current = Some(Self::tree_minimum(root));
        while let Some(node) = current {
            let (k, v) = {
                let nb = node.borrow();
                (nb.key, nb.value.clone())
            };
            f(k, v);
            current = Self::successor(node);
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

type MotionListRef = Rc<RefCell<Vec<Motion>>>;
type VoxelMap = RedBlackTree<Vector2D, MotionListRef>;

fn put_into_map(voxel_map: &mut VoxelMap, voxel: Vector2D, motion: Motion) {
    match voxel_map.get(&voxel) {
        None => {
            let list = Rc::new(RefCell::new(vec![motion]));
            voxel_map.put(voxel, list);
        }
        Some(list) => list.borrow_mut().push(motion),
    }
}

fn recurse(
    voxel_map: &mut VoxelMap,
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
    put_into_map(voxel_map, next_voxel, motion);
    recurse(voxel_map, seen, next_voxel.minus(HORIZONTAL), motion);
    recurse(voxel_map, seen, next_voxel.plus(HORIZONTAL), motion);
    recurse(voxel_map, seen, next_voxel.minus(VERTICAL), motion);
    recurse(voxel_map, seen, next_voxel.plus(VERTICAL), motion);
    recurse(
        voxel_map,
        seen,
        next_voxel.minus(HORIZONTAL).minus(VERTICAL),
        motion,
    );
    recurse(
        voxel_map,
        seen,
        next_voxel.minus(HORIZONTAL).plus(VERTICAL),
        motion,
    );
    recurse(
        voxel_map,
        seen,
        next_voxel.plus(HORIZONTAL).minus(VERTICAL),
        motion,
    );
    recurse(
        voxel_map,
        seen,
        next_voxel.plus(HORIZONTAL).plus(VERTICAL),
        motion,
    );
}

fn reduce_collision_set(motions: &[Motion]) -> Vec<MotionListRef> {
    let mut voxel_map = VoxelMap::new();
    for &motion in motions {
        let mut seen = RedBlackTree::new();
        recurse(&mut voxel_map, &mut seen, voxel_hash(motion.pos_one), motion);
    }
    let mut result = Vec::new();
    voxel_map.for_each(|_, list| {
        if list.borrow().len() > 1 {
            result.push(list);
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

        let all_reduced = reduce_collision_set(&motions);
        let mut collisions = Vec::new();
        for list_ref in all_reduced {
            let reduced = list_ref.borrow();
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
