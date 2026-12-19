mod harness;

use harness::Benchmark;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::{Rc, Weak};

struct SomVector<T> {
    storage: Vec<Option<T>>,
    first_idx: usize,
    last_idx: usize,
}

impl<T: Clone> SomVector<T> {
    fn new(size: usize) -> Self {
        let storage = if size > 0 {
            vec![None; size]
        } else {
            Vec::new()
        };
        Self {
            storage,
            first_idx: 0,
            last_idx: 0,
        }
    }

    fn with(elem: T) -> Self {
        let mut v = Self::new(1);
        v.append(elem);
        v
    }

    fn at(&self, idx: usize) -> Option<T> {
        self.storage.get(idx).cloned().flatten()
    }

    fn append(&mut self, elem: T) {
        if self.storage.is_empty() {
            self.storage.resize(10, None);
        } else if self.last_idx >= self.storage.len() {
            self.storage.resize(self.storage.len() * 2, None);
        }
        self.storage[self.last_idx] = Some(elem);
        self.last_idx += 1;
    }

    fn is_empty(&self) -> bool {
        self.last_idx == self.first_idx
    }

    fn remove_first(&mut self) -> Option<T> {
        if self.is_empty() {
            return None;
        }
        let val = self.storage[self.first_idx].take();
        self.first_idx += 1;
        val
    }

    fn remove_matching<F: Fn(&T) -> bool>(&mut self, matches: F) -> bool {
        if self.is_empty() {
            return false;
        }
        let mut next = vec![None; self.storage.len()];
        let mut new_last = 0;
        let mut found = false;
        for i in self.first_idx..self.last_idx {
            if let Some(it) = self.storage[i].take() {
                if matches(&it) {
                    found = true;
                } else {
                    next[new_last] = Some(it);
                    new_last += 1;
                }
            }
        }
        self.storage = next;
        self.first_idx = 0;
        self.last_idx = new_last;
        found
    }

    fn for_each<F: FnMut(&T)>(&self, mut f: F) {
        for i in self.first_idx..self.last_idx {
            if let Some(item) = &self.storage[i] {
                f(item);
            }
        }
    }

    fn sort_by<F: FnMut(&T, &T) -> std::cmp::Ordering>(&mut self, mut f: F) {
        self.storage[self.first_idx..self.last_idx].sort_by(|a, b| match (a, b) {
            (Some(x), Some(y)) => f(x, y),
            (Some(_), None) => std::cmp::Ordering::Less,
            (None, Some(_)) => std::cmp::Ordering::Greater,
            (None, None) => std::cmp::Ordering::Equal,
        });
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sym {
    #[allow(dead_code)]
    AbsoluteStrongest = 0,
    Required = 1,
    #[allow(dead_code)]
    StrongPreferred = 2,
    Preferred = 3,
    StrongDefault = 4,
    Default = 5,
    #[allow(dead_code)]
    WeakDefault = 6,
    AbsoluteWeakest = 7,
}

#[derive(Clone, Copy)]
struct Strength {
    #[allow(dead_code)]
    symbolic_value: Sym,
    arithmetic_value: i32,
}

impl Strength {
    fn same_as(self, other: Self) -> bool {
        self.arithmetic_value == other.arithmetic_value
    }

    fn stronger(self, other: Self) -> bool {
        self.arithmetic_value < other.arithmetic_value
    }

    fn weaker(self, other: Self) -> bool {
        self.arithmetic_value > other.arithmetic_value
    }

    fn weakest(self, other: Self) -> Self {
        if other.weaker(self) {
            other
        } else {
            self
        }
    }

    fn of(sym: Sym) -> Self {
        match sym {
            Sym::AbsoluteStrongest => Self {
                symbolic_value: sym,
                arithmetic_value: -10000,
            },
            Sym::Required => Self {
                symbolic_value: sym,
                arithmetic_value: -800,
            },
            Sym::StrongPreferred => Self {
                symbolic_value: sym,
                arithmetic_value: -600,
            },
            Sym::Preferred => Self {
                symbolic_value: sym,
                arithmetic_value: -400,
            },
            Sym::StrongDefault => Self {
                symbolic_value: sym,
                arithmetic_value: -200,
            },
            Sym::Default => Self {
                symbolic_value: sym,
                arithmetic_value: 0,
            },
            Sym::WeakDefault => Self {
                symbolic_value: sym,
                arithmetic_value: 500,
            },
            Sym::AbsoluteWeakest => Self {
                symbolic_value: sym,
                arithmetic_value: 10000,
            },
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    None,
    Forward,
    Backward,
}

type VarRef = Rc<RefCell<Variable>>;
type ConstrRef = Rc<RefCell<dyn Constraint>>;
type ConstrWeak = Weak<RefCell<dyn Constraint>>;

struct Variable {
    value: i32,
    constraints: SomVector<ConstrWeak>,
    determined_by: Option<ConstrWeak>,
    mark: i32,
    walk_strength: Strength,
    stay: bool,
}

impl Variable {
    fn new(value: i32) -> VarRef {
        Rc::new(RefCell::new(Self {
            value,
            constraints: SomVector::new(2),
            determined_by: None,
            mark: 0,
            walk_strength: Strength::of(Sym::AbsoluteWeakest),
            stay: true,
        }))
    }

    fn add_constraint(&mut self, c: ConstrWeak) {
        self.constraints.append(c);
    }

    fn remove_constraint(&mut self, c: &ConstrWeak) {
        self.constraints.remove_matching(|it| Weak::ptr_eq(it, c));
        if let Some(ref det) = self.determined_by {
            if Weak::ptr_eq(det, c) {
                self.determined_by = None;
            }
        }
    }

    fn is_known(&self, mark: i32) -> bool {
        self.mark == mark || self.stay || self.determined_by.is_none()
    }
}

trait Constraint {
    fn strength(&self) -> Strength;
    fn is_input(&self) -> bool {
        false
    }
    fn is_satisfied(&self) -> bool;
    fn add_to_graph(&mut self, self_weak: ConstrWeak);
    fn remove_from_graph(&mut self, self_weak: &ConstrWeak);
    fn choose_method(&mut self, mark: i32);
    fn execute(&self);
    fn mark_unsatisfied(&mut self);
    fn get_output(&self) -> VarRef;
    fn recalculate(&self);
    fn mark_inputs(&self, mark: i32);
    fn inputs_known(&self, mark: i32) -> bool;
}

struct BinaryState {
    strength: Strength,
    v1: VarRef,
    v2: VarRef,
    direction: Direction,
}

impl BinaryState {
    fn new(v1: VarRef, v2: VarRef, s: Sym) -> Self {
        Self {
            strength: Strength::of(s),
            v1,
            v2,
            direction: Direction::None,
        }
    }

    fn choose_method(&mut self, mark: i32) {
        let (v1_mark, v1_ws) = {
            let b = self.v1.borrow();
            (b.mark, b.walk_strength)
        };
        let (v2_mark, v2_ws) = {
            let b = self.v2.borrow();
            (b.mark, b.walk_strength)
        };
        if v1_mark == mark {
            self.direction = if v2_mark != mark && self.strength.stronger(v2_ws) {
                Direction::Forward
            } else {
                Direction::None
            };
            return;
        }
        if v2_mark == mark {
            self.direction = if v1_mark != mark && self.strength.stronger(v1_ws) {
                Direction::Backward
            } else {
                Direction::None
            };
            return;
        }
        if v1_ws.weaker(v2_ws) {
            self.direction = if self.strength.stronger(v1_ws) {
                Direction::Backward
            } else {
                Direction::None
            };
            return;
        }
        self.direction = if self.strength.stronger(v2_ws) {
            Direction::Forward
        } else {
            Direction::None
        };
    }

    fn get_output(&self) -> VarRef {
        if self.direction == Direction::Forward {
            self.v2.clone()
        } else {
            self.v1.clone()
        }
    }

    fn get_input(&self) -> VarRef {
        if self.direction == Direction::Forward {
            self.v1.clone()
        } else {
            self.v2.clone()
        }
    }
}

struct EqualityConstraint {
    bin: BinaryState,
}

impl Constraint for EqualityConstraint {
    fn strength(&self) -> Strength {
        self.bin.strength
    }

    fn is_satisfied(&self) -> bool {
        self.bin.direction != Direction::None
    }

    fn add_to_graph(&mut self, self_weak: ConstrWeak) {
        self.bin.v1.borrow_mut().add_constraint(self_weak.clone());
        self.bin.v2.borrow_mut().add_constraint(self_weak);
        self.bin.direction = Direction::None;
    }

    fn remove_from_graph(&mut self, self_weak: &ConstrWeak) {
        self.bin.v1.borrow_mut().remove_constraint(self_weak);
        self.bin.v2.borrow_mut().remove_constraint(self_weak);
        self.bin.direction = Direction::None;
    }

    fn choose_method(&mut self, mark: i32) {
        self.bin.choose_method(mark);
    }

    fn execute(&self) {
        if self.bin.direction == Direction::Forward {
            let val = self.bin.v1.borrow().value;
            self.bin.v2.borrow_mut().value = val;
        } else {
            let val = self.bin.v2.borrow().value;
            self.bin.v1.borrow_mut().value = val;
        }
    }

    fn mark_unsatisfied(&mut self) {
        self.bin.direction = Direction::None;
    }

    fn get_output(&self) -> VarRef {
        self.bin.get_output()
    }

    fn recalculate(&self) {
        let input = self.bin.get_input();
        let output = self.bin.get_output();
        let (ws, stay) = {
            let ib = input.borrow();
            (self.bin.strength.weakest(ib.walk_strength), ib.stay)
        };
        {
            let mut ob = output.borrow_mut();
            ob.walk_strength = ws;
            ob.stay = stay;
        }
        if stay {
            self.execute();
        }
    }

    fn mark_inputs(&self, mark: i32) {
        self.bin.get_input().borrow_mut().mark = mark;
    }

    fn inputs_known(&self, mark: i32) -> bool {
        self.bin.get_input().borrow().is_known(mark)
    }
}

struct ScaleConstraint {
    bin: BinaryState,
    scale: VarRef,
    offset: VarRef,
}

impl Constraint for ScaleConstraint {
    fn strength(&self) -> Strength {
        self.bin.strength
    }

    fn is_satisfied(&self) -> bool {
        self.bin.direction != Direction::None
    }

    fn add_to_graph(&mut self, self_weak: ConstrWeak) {
        self.bin.v1.borrow_mut().add_constraint(self_weak.clone());
        self.bin.v2.borrow_mut().add_constraint(self_weak.clone());
        self.scale.borrow_mut().add_constraint(self_weak.clone());
        self.offset.borrow_mut().add_constraint(self_weak);
        self.bin.direction = Direction::None;
    }

    fn remove_from_graph(&mut self, self_weak: &ConstrWeak) {
        self.bin.v1.borrow_mut().remove_constraint(self_weak);
        self.bin.v2.borrow_mut().remove_constraint(self_weak);
        self.scale.borrow_mut().remove_constraint(self_weak);
        self.offset.borrow_mut().remove_constraint(self_weak);
        self.bin.direction = Direction::None;
    }

    fn choose_method(&mut self, mark: i32) {
        self.bin.choose_method(mark);
    }

    fn execute(&self) {
        let s = self.scale.borrow().value;
        let off = self.offset.borrow().value;
        if self.bin.direction == Direction::Forward {
            let v1 = self.bin.v1.borrow().value;
            self.bin.v2.borrow_mut().value = v1 * s + off;
        } else {
            let v2 = self.bin.v2.borrow().value;
            self.bin.v1.borrow_mut().value = (v2 - off) / s;
        }
    }

    fn mark_unsatisfied(&mut self) {
        self.bin.direction = Direction::None;
    }

    fn get_output(&self) -> VarRef {
        self.bin.get_output()
    }

    fn recalculate(&self) {
        let input = self.bin.get_input();
        let output = self.bin.get_output();
        let (ws, in_stay) = {
            let ib = input.borrow();
            (self.bin.strength.weakest(ib.walk_strength), ib.stay)
        };
        let stay = in_stay && self.scale.borrow().stay && self.offset.borrow().stay;
        {
            let mut ob = output.borrow_mut();
            ob.walk_strength = ws;
            ob.stay = stay;
        }
        if stay {
            self.execute();
        }
    }

    fn mark_inputs(&self, mark: i32) {
        self.bin.get_input().borrow_mut().mark = mark;
        self.scale.borrow_mut().mark = mark;
        self.offset.borrow_mut().mark = mark;
    }

    fn inputs_known(&self, mark: i32) -> bool {
        self.bin.get_input().borrow().is_known(mark)
            && self.scale.borrow().is_known(mark)
            && self.offset.borrow().is_known(mark)
    }
}

struct UnaryConstraint {
    strength: Strength,
    output: VarRef,
    satisfied: bool,
    is_edit: bool,
}

impl Constraint for UnaryConstraint {
    fn strength(&self) -> Strength {
        self.strength
    }

    fn is_input(&self) -> bool {
        self.is_edit
    }

    fn is_satisfied(&self) -> bool {
        self.satisfied
    }

    fn add_to_graph(&mut self, self_weak: ConstrWeak) {
        self.output.borrow_mut().add_constraint(self_weak);
        self.satisfied = false;
    }

    fn remove_from_graph(&mut self, self_weak: &ConstrWeak) {
        self.output.borrow_mut().remove_constraint(self_weak);
        self.satisfied = false;
    }

    fn choose_method(&mut self, mark: i32) {
        let ob = self.output.borrow();
        self.satisfied = ob.mark != mark && self.strength.stronger(ob.walk_strength);
    }

    fn execute(&self) {}

    fn mark_unsatisfied(&mut self) {
        self.satisfied = false;
    }

    fn get_output(&self) -> VarRef {
        self.output.clone()
    }

    fn recalculate(&self) {
        let stay = !self.is_edit;
        {
            let mut ob = self.output.borrow_mut();
            ob.walk_strength = self.strength;
            ob.stay = stay;
        }
        if stay {
            self.execute();
        }
    }

    fn mark_inputs(&self, _mark: i32) {}

    fn inputs_known(&self, _mark: i32) -> bool {
        true
    }
}

struct Plan {
    items: SomVector<ConstrRef>,
}

impl Plan {
    fn new() -> Self {
        Self {
            items: SomVector::new(15),
        }
    }

    fn append(&mut self, c: ConstrRef) {
        self.items.append(c);
    }

    fn execute(&self) {
        self.items.for_each(|c| {
            c.borrow().execute();
        });
    }
}

struct Planner {
    current_mark: i32,
    vars: Vec<VarRef>,
    constraints: Vec<ConstrRef>,
}

impl Planner {
    fn new() -> Self {
        Self {
            current_mark: 1,
            vars: Vec::new(),
            constraints: Vec::new(),
        }
    }

    fn new_mark(&mut self) -> i32 {
        self.current_mark += 1;
        self.current_mark
    }

    fn make_var(&mut self, val: i32) -> VarRef {
        let v = Variable::new(val);
        self.vars.push(v.clone());
        v
    }

    fn register_constraint(&mut self, c: ConstrRef) -> ConstrRef {
        self.constraints.push(c.clone());
        let weak = Rc::downgrade(&c);
        c.borrow_mut().add_to_graph(weak);
        self.incremental_add(&c);
        c
    }

    fn make_edit(&mut self, v: VarRef, s: Sym) -> ConstrRef {
        let c: ConstrRef = Rc::new(RefCell::new(UnaryConstraint {
            strength: Strength::of(s),
            output: v,
            satisfied: false,
            is_edit: true,
        }));
        self.register_constraint(c)
    }

    fn make_stay(&mut self, v: VarRef, s: Sym) -> ConstrRef {
        let c: ConstrRef = Rc::new(RefCell::new(UnaryConstraint {
            strength: Strength::of(s),
            output: v,
            satisfied: false,
            is_edit: false,
        }));
        self.register_constraint(c)
    }

    fn make_equality(&mut self, v1: VarRef, v2: VarRef, s: Sym) -> ConstrRef {
        let c: ConstrRef = Rc::new(RefCell::new(EqualityConstraint {
            bin: BinaryState::new(v1, v2, s),
        }));
        self.register_constraint(c)
    }

    fn make_scale(
        &mut self,
        src: VarRef,
        scale: VarRef,
        offset: VarRef,
        dest: VarRef,
        s: Sym,
    ) -> ConstrRef {
        let c: ConstrRef = Rc::new(RefCell::new(ScaleConstraint {
            bin: BinaryState::new(src, dest, s),
            scale,
            offset,
        }));
        self.register_constraint(c)
    }

    fn destroy_constraint(&mut self, c: &ConstrRef) {
        if c.borrow().is_satisfied() {
            self.incremental_remove(c);
        }
        let weak = Rc::downgrade(c);
        c.borrow_mut().remove_from_graph(&weak);
    }

    fn add_constraints_consuming_to(v: &VarRef, coll: &mut SomVector<ConstrRef>) {
        let (det, cs) = {
            let vb = v.borrow();
            let mut cs = Vec::new();
            vb.constraints.for_each(|w| cs.push(w.clone()));
            (vb.determined_by.clone(), cs)
        };
        for cw in cs {
            if let Some(c) = cw.upgrade() {
                let is_det = det.as_ref().is_some_and(|d| Weak::ptr_eq(d, &cw));
                if !is_det && c.borrow().is_satisfied() {
                    coll.append(c);
                }
            }
        }
    }

    fn remove_propagate_from(&mut self, out: &VarRef) -> SomVector<ConstrRef> {
        let mut unsatisfied = SomVector::new(0);
        {
            let mut ob = out.borrow_mut();
            ob.determined_by = None;
            ob.walk_strength = Strength::of(Sym::AbsoluteWeakest);
            ob.stay = true;
        }
        let mut todo = SomVector::with(out.clone());
        while !todo.is_empty() {
            let v = todo.remove_first().unwrap();
            let (det, cs) = {
                let vb = v.borrow();
                let mut cs = Vec::new();
                vb.constraints.for_each(|w| cs.push(w.clone()));
                (vb.determined_by.clone(), cs)
            };
            for cw in &cs {
                if let Some(c) = cw.upgrade() {
                    if !c.borrow().is_satisfied() {
                        unsatisfied.append(c);
                    }
                }
            }
            for cw in &cs {
                if let Some(c) = cw.upgrade() {
                    let is_det = det.as_ref().is_some_and(|d| Weak::ptr_eq(d, cw));
                    if !is_det && c.borrow().is_satisfied() {
                        let out_var = {
                            let cb = c.borrow();
                            cb.recalculate();
                            cb.get_output()
                        };
                        todo.append(out_var);
                    }
                }
            }
        }
        unsatisfied.sort_by(|c1, c2| {
            let s1 = c1.borrow().strength().arithmetic_value;
            let s2 = c2.borrow().strength().arithmetic_value;
            s1.cmp(&s2)
        });
        unsatisfied
    }

    fn make_plan(&mut self, sources: &mut SomVector<ConstrRef>) -> Plan {
        let mark = self.new_mark();
        let mut plan = Plan::new();
        while !sources.is_empty() {
            let c = sources.remove_first().unwrap();
            let (out, known) = {
                let cb = c.borrow();
                (cb.get_output(), cb.inputs_known(mark))
            };
            if out.borrow().mark != mark && known {
                plan.append(c);
                out.borrow_mut().mark = mark;
                Self::add_constraints_consuming_to(&out, sources);
            }
        }
        plan
    }

    fn satisfy(&mut self, c: &ConstrRef, mark: i32) -> Option<ConstrRef> {
        let is_sat = {
            let mut cb = c.borrow_mut();
            cb.choose_method(mark);
            cb.is_satisfied()
        };
        if is_sat {
            let out = {
                let cb = c.borrow();
                cb.mark_inputs(mark);
                cb.get_output()
            };
            let overridden = {
                let mut ob = out.borrow_mut();
                let prev = ob.determined_by.take().and_then(|w| w.upgrade());
                ob.determined_by = Some(Rc::downgrade(c));
                prev
            };
            if let Some(ref ov) = overridden {
                ov.borrow_mut().mark_unsatisfied();
            }
            if !self.add_propagate(c, mark) {
                panic!("Cycle encountered");
            }
            out.borrow_mut().mark = mark;
            return overridden;
        }
        if c.borrow()
            .strength()
            .same_as(Strength::of(Sym::Required))
        {
            panic!("Could not satisfy a required constraint");
        }
        None
    }

    fn incremental_add(&mut self, c: &ConstrRef) {
        let mark = self.new_mark();
        let mut overridden = self.satisfy(c, mark);
        while let Some(ov) = overridden {
            overridden = self.satisfy(&ov, mark);
        }
    }

    fn incremental_remove(&mut self, c: &ConstrRef) {
        let out = {
            let mut cb = c.borrow_mut();
            let out = cb.get_output();
            cb.mark_unsatisfied();
            cb.remove_from_graph(&Rc::downgrade(c));
            out
        };
        let unsatisfied = self.remove_propagate_from(&out);
        unsatisfied.for_each(|u| {
            self.incremental_add(u);
        });
    }

    fn extract_plan_from_constraints(&mut self, cs: &SomVector<ConstrRef>) -> Plan {
        let mut sources = SomVector::new(0);
        cs.for_each(|c| {
            let cb = c.borrow();
            if cb.is_input() && cb.is_satisfied() {
                sources.append(c.clone());
            }
        });
        self.make_plan(&mut sources)
    }

    fn add_propagate(&mut self, c: &ConstrRef, mark: i32) -> bool {
        let mut todo = SomVector::with(c.clone());
        while !todo.is_empty() {
            let d = todo.remove_first().unwrap();
            let out = d.borrow().get_output();
            if out.borrow().mark == mark {
                self.incremental_remove(c);
                return false;
            }
            d.borrow().recalculate();
            Self::add_constraints_consuming_to(&out, &mut todo);
        }
        true
    }

    fn change(&mut self, var: &VarRef, new_value: i32) {
        let edit_c = self.make_edit(var.clone(), Sym::Preferred);
        let edit_v = SomVector::with(edit_c.clone());
        let plan = self.extract_plan_from_constraints(&edit_v);
        for _ in 0..10 {
            var.borrow_mut().value = new_value;
            plan.execute();
        }
        self.destroy_constraint(&edit_c);
    }
}

fn chain_test(n: i32) {
    let mut planner = Planner::new();
    let count = n as usize;
    let mut variables = Vec::with_capacity(count + 1);
    for _ in 0..=count {
        variables.push(planner.make_var(0));
    }
    for i in 0..count {
        planner.make_equality(variables[i].clone(), variables[i + 1].clone(), Sym::Required);
    }
    planner.make_stay(variables[count].clone(), Sym::StrongDefault);
    let edit_c = planner.make_edit(variables[0].clone(), Sym::Preferred);
    let edit_v = SomVector::with(edit_c.clone());
    let plan = planner.extract_plan_from_constraints(&edit_v);
    for i in 0..100 {
        variables[0].borrow_mut().value = i;
        plan.execute();
        if variables[count].borrow().value != i {
            panic!("Chain test failed!");
        }
    }
    planner.destroy_constraint(&edit_c);
}

fn projection_test(n: i32) {
    let mut planner = Planner::new();
    let mut dests = SomVector::new(0);
    let scale = planner.make_var(10);
    let offset = planner.make_var(1000);
    let mut src = None;
    let mut dst = None;
    for i in 1..=n {
        let s = planner.make_var(i);
        let d = planner.make_var(i);
        dests.append(d.clone());
        planner.make_stay(s.clone(), Sym::Default);
        planner.make_scale(
            s.clone(),
            scale.clone(),
            offset.clone(),
            d.clone(),
            Sym::Required,
        );
        src = Some(s);
        dst = Some(d);
    }
    let src = src.unwrap();
    let dst = dst.unwrap();
    planner.change(&src, 17);
    if dst.borrow().value != 1170 {
        panic!("Projection test 1 failed!");
    }
    planner.change(&dst, 1050);
    if src.borrow().value != 5 {
        panic!("Projection test 2 failed!");
    }
    planner.change(&scale, 5);
    for i in 0..(n - 1) {
        let d = dests.at(i as usize).unwrap();
        if d.borrow().value != (i + 1) * 5 + 1000 {
            panic!("Projection test 3 failed!");
        }
    }
    planner.change(&offset, 2000);
    for i in 0..(n - 1) {
        let d = dests.at(i as usize).unwrap();
        if d.borrow().value != (i + 1) * 5 + 2000 {
            panic!("Projection test 4 failed!");
        }
    }
}

struct DeltaBlue;

impl Benchmark for DeltaBlue {
    type Output = ();

    fn benchmark(&mut self) {}
    fn verify_result(&self, _: ()) -> bool {
        false
    }

    fn inner_benchmark_loop(&mut self, inner_iterations: i32) -> bool {
        chain_test(inner_iterations);
        projection_test(inner_iterations);
        true
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("DeltaBlue", DeltaBlue, 9, 1, 5, 1200)
}
