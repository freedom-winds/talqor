mod harness;

use harness::Benchmark;
use std::process::ExitCode;

const NONE: usize = usize::MAX;

struct SomVector<T> {
    storage: Vec<T>,
    first_idx: usize,
    last_idx: usize,
}

impl<T: Copy + Default> SomVector<T> {
    fn new(size: usize) -> Self {
        let storage = if size > 0 {
            vec![T::default(); size]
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

    fn at(&self, idx: usize) -> T {
        self.storage.get(idx).copied().unwrap_or_default()
    }

    fn append(&mut self, elem: T) {
        if self.storage.is_empty() {
            self.storage.resize(10, T::default());
        } else if self.last_idx >= self.storage.len() {
            self.storage.resize(self.storage.len() * 2, T::default());
        }
        self.storage[self.last_idx] = elem;
        self.last_idx += 1;
    }

    fn is_empty(&self) -> bool {
        self.last_idx == self.first_idx
    }

    fn remove_first(&mut self) -> T {
        if self.is_empty() {
            return T::default();
        }
        let val = self.storage[self.first_idx];
        self.first_idx += 1;
        val
    }

    fn remove(&mut self, obj: T) -> bool
    where
        T: PartialEq,
    {
        if self.is_empty() {
            return false;
        }
        let mut next = vec![T::default(); self.storage.len()];
        let mut new_last = 0;
        let mut found = false;
        for i in self.first_idx..self.last_idx {
            let it = self.storage[i];
            if it == obj {
                found = true;
            } else {
                next[new_last] = it;
                new_last += 1;
            }
        }
        self.storage = next;
        self.first_idx = 0;
        self.last_idx = new_last;
        found
    }

    fn for_each<F: FnMut(T)>(&self, mut f: F) {
        for i in self.first_idx..self.last_idx {
            f(self.storage[i]);
        }
    }

    fn sort_by<F: FnMut(&T, &T) -> std::cmp::Ordering>(&mut self, f: F) {
        self.storage[self.first_idx..self.last_idx].sort_by(f);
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

struct Variable {
    value: i32,
    constraints: SomVector<usize>,
    determined_by: usize,
    mark: i32,
    walk_strength: Strength,
    stay: bool,
}

impl Variable {
    fn new(value: i32) -> Self {
        Self {
            value,
            constraints: SomVector::new(2),
            determined_by: NONE,
            mark: 0,
            walk_strength: Strength::of(Sym::AbsoluteWeakest),
            stay: true,
        }
    }

    fn add_constraint(&mut self, c: usize) {
        self.constraints.append(c);
    }

    fn remove_constraint(&mut self, c: usize) {
        self.constraints.remove(c);
        if self.determined_by == c {
            self.determined_by = NONE;
        }
    }
}

fn is_known(v: &Variable, mark: i32) -> bool {
    v.mark == mark || v.stay || v.determined_by == NONE
}

trait Constraint {
    fn strength(&self) -> Strength;
    fn is_input(&self) -> bool {
        false
    }
    fn is_satisfied(&self) -> bool;
    fn add_to_graph(&mut self, self_id: usize, vars: &mut [Variable]);
    fn remove_from_graph(&mut self, self_id: usize, vars: &mut [Variable]);
    fn choose_method(&mut self, mark: i32, vars: &[Variable]);
    fn execute(&self, vars: &mut [Variable]);
    fn mark_unsatisfied(&mut self);
    fn get_output(&self) -> usize;
    fn recalculate(&self, vars: &mut [Variable]);
    fn mark_inputs(&self, mark: i32, vars: &mut [Variable]);
    fn inputs_known(&self, mark: i32, vars: &[Variable]) -> bool;
}

struct BinaryState {
    strength: Strength,
    v1: usize,
    v2: usize,
    direction: Direction,
}

impl BinaryState {
    fn new(v1: usize, v2: usize, s: Sym) -> Self {
        Self {
            strength: Strength::of(s),
            v1,
            v2,
            direction: Direction::None,
        }
    }

    fn choose_method(&mut self, mark: i32, vars: &[Variable]) {
        if vars[self.v1].mark == mark {
            self.direction = if vars[self.v2].mark != mark
                && self.strength.stronger(vars[self.v2].walk_strength)
            {
                Direction::Forward
            } else {
                Direction::None
            };
            return;
        }
        if vars[self.v2].mark == mark {
            self.direction = if vars[self.v1].mark != mark
                && self.strength.stronger(vars[self.v1].walk_strength)
            {
                Direction::Backward
            } else {
                Direction::None
            };
            return;
        }
        if vars[self.v1].walk_strength.weaker(vars[self.v2].walk_strength) {
            self.direction = if self.strength.stronger(vars[self.v1].walk_strength) {
                Direction::Backward
            } else {
                Direction::None
            };
            return;
        }
        self.direction = if self.strength.stronger(vars[self.v2].walk_strength) {
            Direction::Forward
        } else {
            Direction::None
        };
    }

    fn get_output(&self) -> usize {
        if self.direction == Direction::Forward {
            self.v2
        } else {
            self.v1
        }
    }

    fn get_input(&self) -> usize {
        if self.direction == Direction::Forward {
            self.v1
        } else {
            self.v2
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

    fn add_to_graph(&mut self, self_id: usize, vars: &mut [Variable]) {
        vars[self.bin.v1].add_constraint(self_id);
        vars[self.bin.v2].add_constraint(self_id);
        self.bin.direction = Direction::None;
    }

    fn remove_from_graph(&mut self, self_id: usize, vars: &mut [Variable]) {
        vars[self.bin.v1].remove_constraint(self_id);
        vars[self.bin.v2].remove_constraint(self_id);
        self.bin.direction = Direction::None;
    }

    fn choose_method(&mut self, mark: i32, vars: &[Variable]) {
        self.bin.choose_method(mark, vars);
    }

    fn execute(&self, vars: &mut [Variable]) {
        if self.bin.direction == Direction::Forward {
            let val = vars[self.bin.v1].value;
            vars[self.bin.v2].value = val;
        } else {
            let val = vars[self.bin.v2].value;
            vars[self.bin.v1].value = val;
        }
    }

    fn mark_unsatisfied(&mut self) {
        self.bin.direction = Direction::None;
    }

    fn get_output(&self) -> usize {
        self.bin.get_output()
    }

    fn recalculate(&self, vars: &mut [Variable]) {
        let input = self.bin.get_input();
        let output = self.bin.get_output();
        let ws = self.bin.strength.weakest(vars[input].walk_strength);
        let stay = vars[input].stay;
        vars[output].walk_strength = ws;
        vars[output].stay = stay;
        if stay {
            self.execute(vars);
        }
    }

    fn mark_inputs(&self, mark: i32, vars: &mut [Variable]) {
        let input = self.bin.get_input();
        vars[input].mark = mark;
    }

    fn inputs_known(&self, mark: i32, vars: &[Variable]) -> bool {
        is_known(&vars[self.bin.get_input()], mark)
    }
}

struct ScaleConstraint {
    bin: BinaryState,
    scale: usize,
    offset: usize,
}

impl Constraint for ScaleConstraint {
    fn strength(&self) -> Strength {
        self.bin.strength
    }

    fn is_satisfied(&self) -> bool {
        self.bin.direction != Direction::None
    }

    fn add_to_graph(&mut self, self_id: usize, vars: &mut [Variable]) {
        vars[self.bin.v1].add_constraint(self_id);
        vars[self.bin.v2].add_constraint(self_id);
        vars[self.scale].add_constraint(self_id);
        vars[self.offset].add_constraint(self_id);
        self.bin.direction = Direction::None;
    }

    fn remove_from_graph(&mut self, self_id: usize, vars: &mut [Variable]) {
        vars[self.bin.v1].remove_constraint(self_id);
        vars[self.bin.v2].remove_constraint(self_id);
        vars[self.scale].remove_constraint(self_id);
        vars[self.offset].remove_constraint(self_id);
        self.bin.direction = Direction::None;
    }

    fn choose_method(&mut self, mark: i32, vars: &[Variable]) {
        self.bin.choose_method(mark, vars);
    }

    fn execute(&self, vars: &mut [Variable]) {
        let s = vars[self.scale].value;
        let off = vars[self.offset].value;
        if self.bin.direction == Direction::Forward {
            let v1 = vars[self.bin.v1].value;
            vars[self.bin.v2].value = v1 * s + off;
        } else {
            let v2 = vars[self.bin.v2].value;
            vars[self.bin.v1].value = (v2 - off) / s;
        }
    }

    fn mark_unsatisfied(&mut self) {
        self.bin.direction = Direction::None;
    }

    fn get_output(&self) -> usize {
        self.bin.get_output()
    }

    fn recalculate(&self, vars: &mut [Variable]) {
        let input = self.bin.get_input();
        let output = self.bin.get_output();
        let ws = self.bin.strength.weakest(vars[input].walk_strength);
        let stay = vars[input].stay && vars[self.scale].stay && vars[self.offset].stay;
        vars[output].walk_strength = ws;
        vars[output].stay = stay;
        if stay {
            self.execute(vars);
        }
    }

    fn mark_inputs(&self, mark: i32, vars: &mut [Variable]) {
        let input = self.bin.get_input();
        vars[input].mark = mark;
        vars[self.scale].mark = mark;
        vars[self.offset].mark = mark;
    }

    fn inputs_known(&self, mark: i32, vars: &[Variable]) -> bool {
        let input = self.bin.get_input();
        is_known(&vars[input], mark)
            && is_known(&vars[self.scale], mark)
            && is_known(&vars[self.offset], mark)
    }
}

struct UnaryConstraint {
    strength: Strength,
    output: usize,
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

    fn add_to_graph(&mut self, self_id: usize, vars: &mut [Variable]) {
        vars[self.output].add_constraint(self_id);
        self.satisfied = false;
    }

    fn remove_from_graph(&mut self, self_id: usize, vars: &mut [Variable]) {
        vars[self.output].remove_constraint(self_id);
        self.satisfied = false;
    }

    fn choose_method(&mut self, mark: i32, vars: &[Variable]) {
        self.satisfied = vars[self.output].mark != mark
            && self.strength.stronger(vars[self.output].walk_strength);
    }

    fn execute(&self, _vars: &mut [Variable]) {}

    fn mark_unsatisfied(&mut self) {
        self.satisfied = false;
    }

    fn get_output(&self) -> usize {
        self.output
    }

    fn recalculate(&self, vars: &mut [Variable]) {
        let stay = !self.is_edit;
        vars[self.output].walk_strength = self.strength;
        vars[self.output].stay = stay;
        if stay {
            self.execute(vars);
        }
    }

    fn mark_inputs(&self, _mark: i32, _vars: &mut [Variable]) {}

    fn inputs_known(&self, _mark: i32, _vars: &[Variable]) -> bool {
        true
    }
}

struct Plan {
    items: SomVector<usize>,
}

impl Plan {
    fn new() -> Self {
        Self {
            items: SomVector::new(15),
        }
    }

    fn append(&mut self, c: usize) {
        self.items.append(c);
    }

    fn execute(&self, constraints: &[Box<dyn Constraint>], vars: &mut [Variable]) {
        self.items.for_each(|c| {
            constraints[c].execute(vars);
        });
    }
}

struct Planner {
    current_mark: i32,
    vars: Vec<Variable>,
    constraints: Vec<Box<dyn Constraint>>,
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

    fn make_var(&mut self, val: i32) -> usize {
        let id = self.vars.len();
        self.vars.push(Variable::new(val));
        id
    }

    fn register_constraint(&mut self, c: Box<dyn Constraint>) -> usize {
        let id = self.constraints.len();
        self.constraints.push(c);
        self.constraints[id].add_to_graph(id, &mut self.vars);
        self.incremental_add(id);
        id
    }

    fn make_edit(&mut self, v: usize, s: Sym) -> usize {
        self.register_constraint(Box::new(UnaryConstraint {
            strength: Strength::of(s),
            output: v,
            satisfied: false,
            is_edit: true,
        }))
    }

    fn make_stay(&mut self, v: usize, s: Sym) -> usize {
        self.register_constraint(Box::new(UnaryConstraint {
            strength: Strength::of(s),
            output: v,
            satisfied: false,
            is_edit: false,
        }))
    }

    fn make_equality(&mut self, v1: usize, v2: usize, s: Sym) -> usize {
        self.register_constraint(Box::new(EqualityConstraint {
            bin: BinaryState::new(v1, v2, s),
        }))
    }

    fn make_scale(&mut self, src: usize, scale: usize, offset: usize, dest: usize, s: Sym) -> usize {
        self.register_constraint(Box::new(ScaleConstraint {
            bin: BinaryState::new(src, dest, s),
            scale,
            offset,
        }))
    }

    fn destroy_constraint(&mut self, c: usize) {
        if self.constraints[c].is_satisfied() {
            self.incremental_remove(c);
        }
        self.constraints[c].remove_from_graph(c, &mut self.vars);
    }

    fn add_constraints_consuming_to(
        vars: &[Variable],
        constraints: &[Box<dyn Constraint>],
        v: usize,
        coll: &mut SomVector<usize>,
    ) {
        let det = vars[v].determined_by;
        vars[v].constraints.for_each(|c| {
            if c != det && constraints[c].is_satisfied() {
                coll.append(c);
            }
        });
    }

    fn remove_propagate_from(&mut self, out: usize) -> SomVector<usize> {
        let mut unsatisfied = SomVector::new(0);
        self.vars[out].determined_by = NONE;
        self.vars[out].walk_strength = Strength::of(Sym::AbsoluteWeakest);
        self.vars[out].stay = true;
        let mut todo = SomVector::with(out);
        while !todo.is_empty() {
            let v = todo.remove_first();
            let first = self.vars[v].constraints.first_idx;
            let last = self.vars[v].constraints.last_idx;
            for pos in first..last {
                let c = self.vars[v].constraints.storage[pos];
                if !self.constraints[c].is_satisfied() {
                    unsatisfied.append(c);
                }
            }
            let det = self.vars[v].determined_by;
            for pos in first..last {
                let c = self.vars[v].constraints.storage[pos];
                if c != det && self.constraints[c].is_satisfied() {
                    self.constraints[c].recalculate(&mut self.vars);
                    todo.append(self.constraints[c].get_output());
                }
            }
        }
        let constraints = &self.constraints;
        unsatisfied.sort_by(|&c1, &c2| {
            let s1 = constraints[c1].strength();
            let s2 = constraints[c2].strength();
            s1.arithmetic_value.cmp(&s2.arithmetic_value)
        });
        unsatisfied
    }

    fn make_plan(&mut self, sources: &mut SomVector<usize>) -> Plan {
        let mark = self.new_mark();
        let mut plan = Plan::new();
        while !sources.is_empty() {
            let c = sources.remove_first();
            let out = self.constraints[c].get_output();
            if self.vars[out].mark != mark && self.constraints[c].inputs_known(mark, &self.vars) {
                plan.append(c);
                self.vars[out].mark = mark;
                Self::add_constraints_consuming_to(&self.vars, &self.constraints, out, sources);
            }
        }
        plan
    }

    fn satisfy(&mut self, c: usize, mark: i32) -> usize {
        self.constraints[c].choose_method(mark, &self.vars);
        if self.constraints[c].is_satisfied() {
            self.constraints[c].mark_inputs(mark, &mut self.vars);
            let out = self.constraints[c].get_output();
            let overridden = self.vars[out].determined_by;
            if overridden != NONE {
                self.constraints[overridden].mark_unsatisfied();
            }
            self.vars[out].determined_by = c;
            if !self.add_propagate(c, mark) {
                panic!("Cycle encountered");
            }
            self.vars[out].mark = mark;
            return overridden;
        }
        if self.constraints[c]
            .strength()
            .same_as(Strength::of(Sym::Required))
        {
            panic!("Could not satisfy a required constraint");
        }
        NONE
    }

    fn incremental_add(&mut self, c: usize) {
        let mark = self.new_mark();
        let mut overridden = self.satisfy(c, mark);
        while overridden != NONE {
            overridden = self.satisfy(overridden, mark);
        }
    }

    fn incremental_remove(&mut self, c: usize) {
        let out = self.constraints[c].get_output();
        self.constraints[c].mark_unsatisfied();
        self.constraints[c].remove_from_graph(c, &mut self.vars);
        let unsatisfied = self.remove_propagate_from(out);
        unsatisfied.for_each(|u| {
            self.incremental_add(u);
        });
    }

    fn extract_plan_from_constraints(&mut self, cs: &SomVector<usize>) -> Plan {
        let mut sources = SomVector::new(0);
        cs.for_each(|c| {
            if self.constraints[c].is_input() && self.constraints[c].is_satisfied() {
                sources.append(c);
            }
        });
        self.make_plan(&mut sources)
    }

    fn add_propagate(&mut self, c: usize, mark: i32) -> bool {
        let mut todo = SomVector::with(c);
        while !todo.is_empty() {
            let d = todo.remove_first();
            let out = self.constraints[d].get_output();
            if self.vars[out].mark == mark {
                self.incremental_remove(c);
                return false;
            }
            self.constraints[d].recalculate(&mut self.vars);
            Self::add_constraints_consuming_to(&self.vars, &self.constraints, out, &mut todo);
        }
        true
    }

    fn change(&mut self, var: usize, new_value: i32) {
        let edit_c = self.make_edit(var, Sym::Preferred);
        let edit_v = SomVector::with(edit_c);
        let plan = self.extract_plan_from_constraints(&edit_v);
        for _ in 0..10 {
            self.vars[var].value = new_value;
            plan.execute(&self.constraints, &mut self.vars);
        }
        self.destroy_constraint(edit_c);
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
        planner.make_equality(variables[i], variables[i + 1], Sym::Required);
    }
    planner.make_stay(variables[count], Sym::StrongDefault);
    let edit_c = planner.make_edit(variables[0], Sym::Preferred);
    let edit_v = SomVector::with(edit_c);
    let plan = planner.extract_plan_from_constraints(&edit_v);
    for i in 0..100 {
        planner.vars[variables[0]].value = i;
        plan.execute(&planner.constraints, &mut planner.vars);
        if planner.vars[variables[count]].value != i {
            panic!("Chain test failed!");
        }
    }
    planner.destroy_constraint(edit_c);
}

fn projection_test(n: i32) {
    let mut planner = Planner::new();
    let mut dests = SomVector::new(0);
    let scale = planner.make_var(10);
    let offset = planner.make_var(1000);
    let mut src = NONE;
    let mut dst = NONE;
    for i in 1..=n {
        src = planner.make_var(i);
        dst = planner.make_var(i);
        dests.append(dst);
        planner.make_stay(src, Sym::Default);
        planner.make_scale(src, scale, offset, dst, Sym::Required);
    }
    planner.change(src, 17);
    if planner.vars[dst].value != 1170 {
        panic!("Projection test 1 failed!");
    }
    planner.change(dst, 1050);
    if planner.vars[src].value != 5 {
        panic!("Projection test 2 failed!");
    }
    planner.change(scale, 5);
    for i in 0..(n - 1) {
        let d = dests.at(i as usize);
        if planner.vars[d].value != (i + 1) * 5 + 1000 {
            panic!("Projection test 3 failed!");
        }
    }
    planner.change(offset, 2000);
    for i in 0..(n - 1) {
        let d = dests.at(i as usize);
        if planner.vars[d].value != (i + 1) * 5 + 2000 {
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
