'use strict';

const { Benchmark, runBenchmark } = require('./harness');

class SomVector {
  constructor(size = 0) {
    this.storage = size > 0 ? new Array(size).fill(null) : [];
    this.firstIdx = 0;
    this.lastIdx = 0;
  }
  static with(elem) { const v = new SomVector(1); v.append(elem); return v; }
  at(idx) {
    if (idx < 0 || idx >= this.storage.length) return null;
    return this.storage[idx];
  }
  append(elem) {
    if (this.storage.length === 0) this.storage = new Array(10).fill(null);
    else if (this.lastIdx >= this.storage.length) {
      const target = this.storage.length * 2;
      while (this.storage.length < target) this.storage.push(null);
    }
    this.storage[this.lastIdx] = elem;
    this.lastIdx += 1;
  }
  isEmpty() { return this.lastIdx === this.firstIdx; }
  size() { return this.lastIdx - this.firstIdx; }
  removeFirst() {
    if (this.isEmpty()) return null;
    this.firstIdx += 1;
    return this.storage[this.firstIdx - 1];
  }
  remove(obj) {
    if (this.isEmpty()) return false;
    const next = new Array(this.storage.length).fill(null);
    let newLast = 0;
    let found = false;
    for (let i = this.firstIdx; i < this.lastIdx; i += 1) {
      const it = this.storage[i];
      if (it === obj) found = true;
      else { next[newLast] = it; newLast += 1; }
    }
    this.storage = next;
    this.firstIdx = 0;
    this.lastIdx = newLast;
    return found;
  }
  forEach(fn) {
    for (let i = this.firstIdx; i < this.lastIdx; i += 1) fn(this.storage[i]);
  }
  sort(less) {
    const slice = this.storage.slice(this.firstIdx, this.lastIdx);
    slice.sort((a, b) => (less(a, b) ? -1 : less(b, a) ? 1 : 0));
    for (let i = 0; i < slice.length; i += 1) this.storage[this.firstIdx + i] = slice[i];
  }
}

const SYM_ABS_STRONGEST = 0;
const SYM_REQUIRED = 1;
const SYM_STRONG_PREFERRED = 2;
const SYM_PREFERRED = 3;
const SYM_STRONG_DEFAULT = 4;
const SYM_DEFAULT = 5;
const SYM_WEAK_DEFAULT = 6;
const SYM_ABS_WEAKEST = 7;

class Strength {
  constructor(sym, val) { this.symbolicValue = sym; this.arithmeticValue = val; }
  sameAs(s) { return this.arithmeticValue === s.arithmeticValue; }
  stronger(s) { return this.arithmeticValue < s.arithmeticValue; }
  weaker(s) { return this.arithmeticValue > s.arithmeticValue; }
  strongest(s) { return s.stronger(this) ? s : this; }
  weakest(s) { return s.weaker(this) ? s : this; }
  static of(sym) { return STRENGTH_TABLE[sym]; }
}

const STRENGTH_TABLE = [
  new Strength(SYM_ABS_STRONGEST, -10000),
  new Strength(SYM_REQUIRED, -800),
  new Strength(SYM_STRONG_PREFERRED, -600),
  new Strength(SYM_PREFERRED, -400),
  new Strength(SYM_STRONG_DEFAULT, -200),
  new Strength(SYM_DEFAULT, 0),
  new Strength(SYM_WEAK_DEFAULT, 500),
  new Strength(SYM_ABS_WEAKEST, 10000),
];

const DIR_NONE = 0;
const DIR_FORWARD = 1;
const DIR_BACKWARD = 2;

class Variable {
  constructor(v = 0) {
    this.value = v;
    this.constraints = new SomVector(2);
    this.determinedBy = null;
    this.mark = 0;
    this.walkStrength = Strength.of(SYM_ABS_WEAKEST);
    this.stay = true;
  }
  addConstraint(c) { this.constraints.append(c); }
  removeConstraint(c) {
    this.constraints.remove(c);
    if (this.determinedBy === c) this.determinedBy = null;
  }
}

class AbstractConstraint {
  constructor(sym) { this.strength = Strength.of(sym); }
  isInput() { return false; }
  addConstraint(planner) { this.addToGraph(); planner.incrementalAdd(this); }
  destroyConstraint(planner) {
    if (this.isSatisfied()) planner.incrementalRemove(this);
    this.removeFromGraph();
  }
  satisfy(mark, planner) {
    this.chooseMethod(mark);
    if (this.isSatisfied()) {
      this.markInputs(mark);
      const out = this.getOutput();
      const overridden = out.determinedBy;
      if (overridden !== null) overridden.markUnsatisfied();
      out.determinedBy = this;
      if (!planner.addPropagate(this, mark)) throw new Error('Cycle encountered');
      out.mark = mark;
      return overridden;
    }
    if (this.strength.sameAs(Strength.of(SYM_REQUIRED))) {
      throw new Error('Could not satisfy a required constraint');
    }
    return null;
  }
}

class Plan {
  constructor() { this.items = new SomVector(15); }
  append(c) { this.items.append(c); }
  execute() { this.items.forEach((c) => c.execute()); }
}

class Planner {
  constructor() { this.currentMark = 1; }
  newMark() { this.currentMark += 1; return this.currentMark; }

  static addConstraintsConsumingTo(v, coll) {
    const det = v.determinedBy;
    v.constraints.forEach((c) => {
      if (c !== det && c.isSatisfied()) coll.append(c);
    });
  }

  removePropagateFrom(out) {
    const unsatisfied = new SomVector();
    out.determinedBy = null;
    out.walkStrength = Strength.of(SYM_ABS_WEAKEST);
    out.stay = true;
    const todo = SomVector.with(out);
    while (!todo.isEmpty()) {
      const v = todo.removeFirst();
      v.constraints.forEach((c) => { if (!c.isSatisfied()) unsatisfied.append(c); });
      const det = v.determinedBy;
      v.constraints.forEach((c) => {
        if (c !== det && c.isSatisfied()) { c.recalculate(); todo.append(c.getOutput()); }
      });
    }
    unsatisfied.sort((c1, c2) => c1.strength.stronger(c2.strength));
    return unsatisfied;
  }

  makePlan(sources) {
    const mark = this.newMark();
    const plan = new Plan();
    while (!sources.isEmpty()) {
      const c = sources.removeFirst();
      if (c.getOutput().mark !== mark && c.inputsKnown(mark)) {
        plan.append(c);
        c.getOutput().mark = mark;
        Planner.addConstraintsConsumingTo(c.getOutput(), sources);
      }
    }
    return plan;
  }

  incrementalAdd(c) {
    const mark = this.newMark();
    let overridden = c.satisfy(mark, this);
    while (overridden !== null) overridden = overridden.satisfy(mark, this);
  }

  incrementalRemove(c) {
    const out = c.getOutput();
    c.markUnsatisfied();
    c.removeFromGraph();
    const unsatisfied = this.removePropagateFrom(out);
    unsatisfied.forEach((u) => this.incrementalAdd(u));
  }

  extractPlanFromConstraints(cs) {
    const sources = new SomVector();
    cs.forEach((c) => { if (c.isInput() && c.isSatisfied()) sources.append(c); });
    return this.makePlan(sources);
  }

  addPropagate(c, mark) {
    const todo = SomVector.with(c);
    while (!todo.isEmpty()) {
      const d = todo.removeFirst();
      if (d.getOutput().mark === mark) { this.incrementalRemove(c); return false; }
      d.recalculate();
      Planner.addConstraintsConsumingTo(d.getOutput(), todo);
    }
    return true;
  }

  change(v, newValue) {
    const editC = new EditConstraint(v, SYM_PREFERRED, this);
    const plan = this.extractPlanFromConstraints(SomVector.with(editC));
    for (let i = 0; i < 10; i += 1) { v.value = newValue; plan.execute(); }
    editC.destroyConstraint(this);
  }
}

class BinaryConstraint extends AbstractConstraint {
  constructor(v1, v2, sym) {
    super(sym);
    this.v1 = v1;
    this.v2 = v2;
    this.direction = DIR_NONE;
  }
  static isKnown(v, mark) { return v.mark === mark || v.stay || v.determinedBy === null; }
  isSatisfied() { return this.direction !== DIR_NONE; }
  addToGraph() {
    this.v1.addConstraint(this);
    this.v2.addConstraint(this);
    this.direction = DIR_NONE;
  }
  removeFromGraph() {
    if (this.v1 !== null) this.v1.removeConstraint(this);
    if (this.v2 !== null) this.v2.removeConstraint(this);
    this.direction = DIR_NONE;
  }
  chooseMethod(mark) {
    if (this.v1.mark === mark) {
      this.direction = (this.v2.mark !== mark && this.strength.stronger(this.v2.walkStrength)) ? DIR_FORWARD : DIR_NONE;
      return;
    }
    if (this.v2.mark === mark) {
      this.direction = (this.v1.mark !== mark && this.strength.stronger(this.v1.walkStrength)) ? DIR_BACKWARD : DIR_NONE;
      return;
    }
    if (this.v1.walkStrength.weaker(this.v2.walkStrength)) {
      this.direction = this.strength.stronger(this.v1.walkStrength) ? DIR_BACKWARD : DIR_NONE;
      return;
    }
    this.direction = this.strength.stronger(this.v2.walkStrength) ? DIR_FORWARD : DIR_NONE;
  }
  markInputs(mark) {
    if (this.direction === DIR_FORWARD) this.v1.mark = mark;
    else this.v2.mark = mark;
  }
  inputsKnown(mark) {
    return BinaryConstraint.isKnown(this.direction === DIR_FORWARD ? this.v1 : this.v2, mark);
  }
  markUnsatisfied() { this.direction = DIR_NONE; }
  getOutput() { return this.direction === DIR_FORWARD ? this.v2 : this.v1; }
  recalculate() {
    const input = this.direction === DIR_FORWARD ? this.v1 : this.v2;
    const output = this.direction === DIR_FORWARD ? this.v2 : this.v1;
    output.walkStrength = this.strength.weakest(input.walkStrength);
    output.stay = input.stay;
    if (output.stay) this.execute();
  }
}

class UnaryConstraint extends AbstractConstraint {
  constructor(v, sym) {
    super(sym);
    this.output = v;
    this.satisfied = false;
  }
  isSatisfied() { return this.satisfied; }
  addToGraph() { this.output.addConstraint(this); this.satisfied = false; }
  removeFromGraph() { if (this.output !== null) this.output.removeConstraint(this); this.satisfied = false; }
  chooseMethod(mark) {
    this.satisfied = this.output.mark !== mark && this.strength.stronger(this.output.walkStrength);
  }
  markInputs(_mark) {}
  inputsKnown(_mark) { return true; }
  markUnsatisfied() { this.satisfied = false; }
  getOutput() { return this.output; }
  recalculate() {
    this.output.walkStrength = this.strength;
    this.output.stay = !this.isInput();
    if (this.output.stay) this.execute();
  }
}

class EditConstraint extends UnaryConstraint {
  constructor(v, sym, planner) { super(v, sym); this.addConstraint(planner); }
  isInput() { return true; }
  execute() {}
}

class StayConstraint extends UnaryConstraint {
  constructor(v, sym, planner) { super(v, sym); this.addConstraint(planner); }
  execute() {}
}

class EqualityConstraint extends BinaryConstraint {
  constructor(v1, v2, sym, planner) { super(v1, v2, sym); this.addConstraint(planner); }
  execute() {
    if (this.direction === DIR_FORWARD) this.v2.value = this.v1.value;
    else this.v1.value = this.v2.value;
  }
}

class ScaleConstraint extends BinaryConstraint {
  constructor(src, scale, offset, dest, sym, planner) {
    super(src, dest, sym);
    this.scale = scale;
    this.offset = offset;
    this.addConstraint(planner);
  }
  addToGraph() {
    this.v1.addConstraint(this);
    this.v2.addConstraint(this);
    this.scale.addConstraint(this);
    this.offset.addConstraint(this);
    this.direction = DIR_NONE;
  }
  removeFromGraph() {
    if (this.v1 !== null) this.v1.removeConstraint(this);
    if (this.v2 !== null) this.v2.removeConstraint(this);
    if (this.scale !== null) this.scale.removeConstraint(this);
    if (this.offset !== null) this.offset.removeConstraint(this);
    this.direction = DIR_NONE;
  }
  execute() {
    if (this.direction === DIR_FORWARD) this.v2.value = this.v1.value * this.scale.value + this.offset.value;
    else this.v1.value = Math.trunc((this.v2.value - this.offset.value) / this.scale.value);
  }
  markInputs(mark) {
    if (this.direction === DIR_FORWARD) this.v1.mark = mark;
    else this.v2.mark = mark;
    this.scale.mark = mark;
    this.offset.mark = mark;
  }
  inputsKnown(mark) {
    const inp = this.direction === DIR_FORWARD ? this.v1 : this.v2;
    return BinaryConstraint.isKnown(inp, mark) &&
      BinaryConstraint.isKnown(this.scale, mark) &&
      BinaryConstraint.isKnown(this.offset, mark);
  }
  recalculate() {
    const inp = this.direction === DIR_FORWARD ? this.v1 : this.v2;
    const out = this.direction === DIR_FORWARD ? this.v2 : this.v1;
    out.walkStrength = this.strength.weakest(inp.walkStrength);
    out.stay = inp.stay && this.scale.stay && this.offset.stay;
    if (out.stay) this.execute();
  }
}

function chainTest(n) {
  const planner = new Planner();
  const variables = new Array(n + 1);
  for (let i = 0; i <= n; i += 1) variables[i] = new Variable(0);
  for (let i = 0; i < n; i += 1) new EqualityConstraint(variables[i], variables[i + 1], SYM_REQUIRED, planner);
  new StayConstraint(variables[n], SYM_STRONG_DEFAULT, planner);
  const editC = new EditConstraint(variables[0], SYM_PREFERRED, planner);
  const plan = planner.extractPlanFromConstraints(SomVector.with(editC));
  for (let i = 0; i < 100; i += 1) {
    variables[0].value = i;
    plan.execute();
    if (variables[n].value !== i) throw new Error('Chain test failed!');
  }
  editC.destroyConstraint(planner);
}

function projectionTest(n) {
  const planner = new Planner();
  const dests = new SomVector();
  const scale = new Variable(10);
  const offset = new Variable(1000);
  let src = null;
  let dst = null;
  for (let i = 1; i <= n; i += 1) {
    src = new Variable(i);
    dst = new Variable(i);
    dests.append(dst);
    new StayConstraint(src, SYM_DEFAULT, planner);
    new ScaleConstraint(src, scale, offset, dst, SYM_REQUIRED, planner);
  }
  planner.change(src, 17);
  if (dst.value !== 1170) throw new Error('Projection test 1 failed!');
  planner.change(dst, 1050);
  if (src.value !== 5) throw new Error('Projection test 2 failed!');
  planner.change(scale, 5);
  for (let i = 0; i < n - 1; i += 1) {
    if (dests.at(i).value !== (i + 1) * 5 + 1000) throw new Error('Projection test 3 failed!');
  }
  planner.change(offset, 2000);
  for (let i = 0; i < n - 1; i += 1) {
    if (dests.at(i).value !== (i + 1) * 5 + 2000) throw new Error('Projection test 4 failed!');
  }
}

class DeltaBlue extends Benchmark {
  innerBenchmarkLoop(innerIterations) {
    chainTest(innerIterations);
    projectionTest(innerIterations);
    return true;
  }
}

// === AWFY HARNESS ===
runBenchmark('DeltaBlue', DeltaBlue, 9, 1, 5, 1200);
