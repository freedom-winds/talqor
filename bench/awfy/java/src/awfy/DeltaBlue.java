package awfy;

import java.util.Arrays;
import java.util.Comparator;

public final class DeltaBlue extends Harness.Benchmark {
  private interface ForEachInterface<T> {
    void apply(T elem);
  }

  private static final class SomVector<T> {
    private Object[] storage;
    private int firstIdx;
    private int lastIdx;

    SomVector() {
      this(0);
    }

    SomVector(int size) {
      this.storage = (size > 0) ? new Object[size] : new Object[0];
    }

    static <T> SomVector<T> with(T elem) {
      SomVector<T> v = new SomVector<T>(1);
      v.append(elem);
      return v;
    }

    @SuppressWarnings("unchecked")
    T at(int idx) {
      if (idx < 0 || idx >= storage.length) {
        return null;
      }
      return (T) storage[idx];
    }

    void append(T elem) {
      if (storage.length == 0) {
        storage = new Object[10];
      } else if (lastIdx >= storage.length) {
        storage = Arrays.copyOf(storage, storage.length * 2);
      }
      storage[lastIdx] = elem;
      lastIdx += 1;
    }

    boolean isEmpty() {
      return lastIdx == firstIdx;
    }

    @SuppressWarnings("unchecked")
    T removeFirst() {
      if (isEmpty()) {
        return null;
      }
      firstIdx += 1;
      return (T) storage[firstIdx - 1];
    }

    boolean remove(T obj) {
      if (isEmpty()) {
        return false;
      }
      Object[] next = new Object[storage.length];
      int newLast = 0;
      boolean found = false;
      for (int i = firstIdx; i < lastIdx; i += 1) {
        Object it = storage[i];
        if (it == obj) {
          found = true;
        } else {
          next[newLast] = it;
          newLast += 1;
        }
      }
      storage = next;
      firstIdx = 0;
      lastIdx = newLast;
      return found;
    }

    @SuppressWarnings("unchecked")
    void forEach(ForEachInterface<T> fn) {
      for (int i = firstIdx; i < lastIdx; i += 1) {
        fn.apply((T) storage[i]);
      }
    }

    @SuppressWarnings("unchecked")
    void sort(Comparator<T> cmp) {
      if (lastIdx - firstIdx > 1) {
        Arrays.sort((T[]) storage, firstIdx, lastIdx, cmp);
      }
    }
  }

  private enum Sym {
    ABSOLUTE_STRONGEST,
    REQUIRED,
    STRONG_PREFERRED,
    PREFERRED,
    STRONG_DEFAULT,
    DEFAULT,
    WEAK_DEFAULT,
    ABSOLUTE_WEAKEST
  }

  private static final class Strength {
    private static final Strength[] TABLE = new Strength[] {
        new Strength(Sym.ABSOLUTE_STRONGEST, -10000),
        new Strength(Sym.REQUIRED, -800),
        new Strength(Sym.STRONG_PREFERRED, -600),
        new Strength(Sym.PREFERRED, -400),
        new Strength(Sym.STRONG_DEFAULT, -200),
        new Strength(Sym.DEFAULT, 0),
        new Strength(Sym.WEAK_DEFAULT, 500),
        new Strength(Sym.ABSOLUTE_WEAKEST, 10000),
    };

    final Sym symbolicValue;
    final int arithmeticValue;

    Strength(Sym sym, int val) {
      this.symbolicValue = sym;
      this.arithmeticValue = val;
    }

    boolean sameAs(Strength s) {
      return arithmeticValue == s.arithmeticValue;
    }

    boolean stronger(Strength s) {
      return arithmeticValue < s.arithmeticValue;
    }

    boolean weaker(Strength s) {
      return arithmeticValue > s.arithmeticValue;
    }

    Strength strongest(Strength s) {
      return s.stronger(this) ? s : this;
    }

    Strength weakest(Strength s) {
      return s.weaker(this) ? s : this;
    }

    static Strength of(Sym sym) {
      return TABLE[sym.ordinal()];
    }
  }

  private enum Direction {
    NONE,
    FORWARD,
    BACKWARD
  }

  private static final class Variable {
    int value;
    final SomVector<AbstractConstraint> constraints = new SomVector<AbstractConstraint>(2);
    AbstractConstraint determinedBy;
    int mark;
    Strength walkStrength = Strength.of(Sym.ABSOLUTE_WEAKEST);
    boolean stay = true;

    Variable() {
      this(0);
    }

    Variable(int v) {
      this.value = v;
    }

    void addConstraint(AbstractConstraint c) {
      constraints.append(c);
    }

    void removeConstraint(AbstractConstraint c) {
      constraints.remove(c);
      if (determinedBy == c) {
        determinedBy = null;
      }
    }
  }

  private static abstract class AbstractConstraint {
    final Strength strength;

    AbstractConstraint(Sym s) {
      this.strength = Strength.of(s);
    }

    boolean isInput() {
      return false;
    }

    abstract boolean isSatisfied();
    abstract void addToGraph();
    abstract void removeFromGraph();
    abstract void chooseMethod(int mark);
    abstract void execute();
    abstract void markUnsatisfied();
    abstract Variable getOutput();
    abstract void recalculate();
    abstract void markInputs(int mark);
    abstract boolean inputsKnown(int mark);

    void addConstraint(Planner planner) {
      addToGraph();
      planner.incrementalAdd(this);
    }

    void destroyConstraint(Planner planner) {
      if (isSatisfied()) {
        planner.incrementalRemove(this);
      }
      removeFromGraph();
    }

    AbstractConstraint satisfy(int mark, Planner planner) {
      chooseMethod(mark);
      if (isSatisfied()) {
        markInputs(mark);
        Variable out = getOutput();
        AbstractConstraint overridden = out.determinedBy;
        if (overridden != null) {
          overridden.markUnsatisfied();
        }
        out.determinedBy = this;
        if (!planner.addPropagate(this, mark)) {
          throw new RuntimeException("Cycle encountered");
        }
        out.mark = mark;
        return overridden;
      }
      if (strength.sameAs(Strength.of(Sym.REQUIRED))) {
        throw new RuntimeException("Could not satisfy a required constraint");
      }
      return null;
    }
  }

  private static final class Plan {
    private final SomVector<AbstractConstraint> items = new SomVector<AbstractConstraint>(15);

    void append(AbstractConstraint c) {
      items.append(c);
    }

    void execute() {
      items.forEach(c -> c.execute());
    }
  }

  private static final class Planner {
    private int currentMark = 1;

    private int newMark() {
      currentMark += 1;
      return currentMark;
    }

    private static void addConstraintsConsumingTo(
        Variable v,
        final SomVector<AbstractConstraint> coll) {
      final AbstractConstraint det = v.determinedBy;
      v.constraints.forEach(c -> {
        if (c != det && c.isSatisfied()) {
          coll.append(c);
        }
      });
    }

    private SomVector<AbstractConstraint> removePropagateFrom(Variable out) {
      final SomVector<AbstractConstraint> unsatisfied = new SomVector<AbstractConstraint>();
      out.determinedBy = null;
      out.walkStrength = Strength.of(Sym.ABSOLUTE_WEAKEST);
      out.stay = true;
      final SomVector<Variable> todo = SomVector.with(out);
      while (!todo.isEmpty()) {
        Variable v = todo.removeFirst();
        v.constraints.forEach(c -> {
          if (!c.isSatisfied()) {
            unsatisfied.append(c);
          }
        });
        final AbstractConstraint det = v.determinedBy;
        v.constraints.forEach(c -> {
          if (c != det && c.isSatisfied()) {
            c.recalculate();
            todo.append(c.getOutput());
          }
        });
      }
      unsatisfied.sort((c1, c2) -> Integer.compare(c1.strength.arithmeticValue, c2.strength.arithmeticValue));
      return unsatisfied;
    }

    private Plan makePlan(SomVector<AbstractConstraint> sources) {
      int mark = newMark();
      Plan plan = new Plan();
      while (!sources.isEmpty()) {
        AbstractConstraint c = sources.removeFirst();
        if (c.getOutput().mark != mark && c.inputsKnown(mark)) {
          plan.append(c);
          c.getOutput().mark = mark;
          addConstraintsConsumingTo(c.getOutput(), sources);
        }
      }
      return plan;
    }

    void incrementalAdd(AbstractConstraint c) {
      int mark = newMark();
      AbstractConstraint overridden = c.satisfy(mark, this);
      while (overridden != null) {
        overridden = overridden.satisfy(mark, this);
      }
    }

    void incrementalRemove(AbstractConstraint c) {
      Variable out = c.getOutput();
      c.markUnsatisfied();
      c.removeFromGraph();
      SomVector<AbstractConstraint> unsatisfied = removePropagateFrom(out);
      unsatisfied.forEach(u -> incrementalAdd(u));
    }

    Plan extractPlanFromConstraints(SomVector<AbstractConstraint> cs) {
      final SomVector<AbstractConstraint> sources = new SomVector<AbstractConstraint>();
      cs.forEach(c -> {
        if (c.isInput() && c.isSatisfied()) {
          sources.append(c);
        }
      });
      return makePlan(sources);
    }

    boolean addPropagate(AbstractConstraint c, int mark) {
      SomVector<AbstractConstraint> todo = SomVector.with(c);
      while (!todo.isEmpty()) {
        AbstractConstraint d = todo.removeFirst();
        if (d.getOutput().mark == mark) {
          incrementalRemove(c);
          return false;
        }
        d.recalculate();
        addConstraintsConsumingTo(d.getOutput(), todo);
      }
      return true;
    }

    void change(Variable var, int newValue) {
      EditConstraint editC = new EditConstraint(var, Sym.PREFERRED, this);
      SomVector<AbstractConstraint> editV = SomVector.with((AbstractConstraint) editC);
      Plan plan = extractPlanFromConstraints(editV);
      for (int i = 0; i < 10; i += 1) {
        var.value = newValue;
        plan.execute();
      }
      editC.destroyConstraint(this);
    }
  }

  private static abstract class BinaryConstraint extends AbstractConstraint {
    protected final Variable v1;
    protected final Variable v2;
    protected Direction direction = Direction.NONE;

    BinaryConstraint(Variable v1, Variable v2, Sym s) {
      super(s);
      this.v1 = v1;
      this.v2 = v2;
    }

    protected static boolean isKnown(Variable v, int mark) {
      return v.mark == mark || v.stay || v.determinedBy == null;
    }

    @Override
    boolean isSatisfied() {
      return direction != Direction.NONE;
    }

    @Override
    void addToGraph() {
      v1.addConstraint(this);
      v2.addConstraint(this);
      direction = Direction.NONE;
    }

    @Override
    void removeFromGraph() {
      if (v1 != null) {
        v1.removeConstraint(this);
      }
      if (v2 != null) {
        v2.removeConstraint(this);
      }
      direction = Direction.NONE;
    }

    @Override
    void chooseMethod(int mark) {
      if (v1.mark == mark) {
        direction = (v2.mark != mark && strength.stronger(v2.walkStrength))
            ? Direction.FORWARD
            : Direction.NONE;
        return;
      }
      if (v2.mark == mark) {
        direction = (v1.mark != mark && strength.stronger(v1.walkStrength))
            ? Direction.BACKWARD
            : Direction.NONE;
        return;
      }
      if (v1.walkStrength.weaker(v2.walkStrength)) {
        direction = strength.stronger(v1.walkStrength) ? Direction.BACKWARD : Direction.NONE;
        return;
      }
      direction = strength.stronger(v2.walkStrength) ? Direction.FORWARD : Direction.NONE;
    }

    @Override
    void markInputs(int mark) {
      if (direction == Direction.FORWARD) {
        v1.mark = mark;
      } else {
        v2.mark = mark;
      }
    }

    @Override
    boolean inputsKnown(int mark) {
      return isKnown((direction == Direction.FORWARD) ? v1 : v2, mark);
    }

    @Override
    void markUnsatisfied() {
      direction = Direction.NONE;
    }

    @Override
    Variable getOutput() {
      return (direction == Direction.FORWARD) ? v2 : v1;
    }

    @Override
    void recalculate() {
      Variable input = (direction == Direction.FORWARD) ? v1 : v2;
      Variable output = (direction == Direction.FORWARD) ? v2 : v1;
      output.walkStrength = strength.weakest(input.walkStrength);
      output.stay = input.stay;
      if (output.stay) {
        execute();
      }
    }
  }

  private static abstract class UnaryConstraint extends AbstractConstraint {
    protected final Variable output;
    protected boolean satisfied;

    UnaryConstraint(Variable v, Sym s) {
      super(s);
      this.output = v;
    }

    @Override
    boolean isSatisfied() {
      return satisfied;
    }

    @Override
    void addToGraph() {
      output.addConstraint(this);
      satisfied = false;
    }

    @Override
    void removeFromGraph() {
      if (output != null) {
        output.removeConstraint(this);
      }
      satisfied = false;
    }

    @Override
    void chooseMethod(int mark) {
      satisfied = output.mark != mark && strength.stronger(output.walkStrength);
    }

    @Override
    void markInputs(int mark) {}

    @Override
    boolean inputsKnown(int mark) {
      return true;
    }

    @Override
    void markUnsatisfied() {
      satisfied = false;
    }

    @Override
    Variable getOutput() {
      return output;
    }

    @Override
    void recalculate() {
      output.walkStrength = strength;
      output.stay = !isInput();
      if (output.stay) {
        execute();
      }
    }
  }

  private static final class EditConstraint extends UnaryConstraint {
    EditConstraint(Variable v, Sym s, Planner planner) {
      super(v, s);
      addConstraint(planner);
    }

    @Override
    boolean isInput() {
      return true;
    }

    @Override
    void execute() {}
  }

  private static final class StayConstraint extends UnaryConstraint {
    StayConstraint(Variable v, Sym s, Planner planner) {
      super(v, s);
      addConstraint(planner);
    }

    @Override
    void execute() {}
  }

  private static final class EqualityConstraint extends BinaryConstraint {
    EqualityConstraint(Variable v1, Variable v2, Sym s, Planner planner) {
      super(v1, v2, s);
      addConstraint(planner);
    }

    @Override
    void execute() {
      if (direction == Direction.FORWARD) {
        v2.value = v1.value;
      } else {
        v1.value = v2.value;
      }
    }
  }

  private static final class ScaleConstraint extends BinaryConstraint {
    private final Variable scale;
    private final Variable offset;

    ScaleConstraint(
        Variable src,
        Variable scale,
        Variable offset,
        Variable dest,
        Sym s,
        Planner planner) {
      super(src, dest, s);
      this.scale = scale;
      this.offset = offset;
      addConstraint(planner);
    }

    @Override
    void addToGraph() {
      v1.addConstraint(this);
      v2.addConstraint(this);
      scale.addConstraint(this);
      offset.addConstraint(this);
      direction = Direction.NONE;
    }

    @Override
    void removeFromGraph() {
      if (v1 != null) {
        v1.removeConstraint(this);
      }
      if (v2 != null) {
        v2.removeConstraint(this);
      }
      if (scale != null) {
        scale.removeConstraint(this);
      }
      if (offset != null) {
        offset.removeConstraint(this);
      }
      direction = Direction.NONE;
    }

    @Override
    void execute() {
      if (direction == Direction.FORWARD) {
        v2.value = v1.value * scale.value + offset.value;
      } else {
        v1.value = (v2.value - offset.value) / scale.value;
      }
    }

    @Override
    void markInputs(int mark) {
      if (direction == Direction.FORWARD) {
        v1.mark = mark;
      } else {
        v2.mark = mark;
      }
      scale.mark = mark;
      offset.mark = mark;
    }

    @Override
    boolean inputsKnown(int mark) {
      Variable in = (direction == Direction.FORWARD) ? v1 : v2;
      return isKnown(in, mark) && isKnown(scale, mark) && isKnown(offset, mark);
    }

    @Override
    void recalculate() {
      Variable input = (direction == Direction.FORWARD) ? v1 : v2;
      Variable output = (direction == Direction.FORWARD) ? v2 : v1;
      output.walkStrength = strength.weakest(input.walkStrength);
      output.stay = input.stay && scale.stay && offset.stay;
      if (output.stay) {
        execute();
      }
    }
  }

  private static void chainTest(int n) {
    Planner planner = new Planner();
    Variable[] variables = new Variable[n + 1];
    for (int i = 0; i <= n; i += 1) {
      variables[i] = new Variable();
    }
    for (int i = 0; i < n; i += 1) {
      new EqualityConstraint(variables[i], variables[i + 1], Sym.REQUIRED, planner);
    }
    new StayConstraint(variables[n], Sym.STRONG_DEFAULT, planner);
    EditConstraint editC = new EditConstraint(variables[0], Sym.PREFERRED, planner);
    SomVector<AbstractConstraint> editV = SomVector.with((AbstractConstraint) editC);
    Plan plan = planner.extractPlanFromConstraints(editV);
    for (int i = 0; i < 100; i += 1) {
      variables[0].value = i;
      plan.execute();
      if (variables[n].value != i) {
        throw new RuntimeException("Chain test failed!");
      }
    }
    editC.destroyConstraint(planner);
  }

  private static void projectionTest(int n) {
    Planner planner = new Planner();
    SomVector<Variable> dests = new SomVector<Variable>();
    Variable scale = new Variable(10);
    Variable offset = new Variable(1000);
    Variable src = null;
    Variable dst = null;
    for (int i = 1; i <= n; i += 1) {
      src = new Variable(i);
      dst = new Variable(i);
      dests.append(dst);
      new StayConstraint(src, Sym.DEFAULT, planner);
      new ScaleConstraint(src, scale, offset, dst, Sym.REQUIRED, planner);
    }
    planner.change(src, 17);
    if (dst.value != 1170) {
      throw new RuntimeException("Projection test 1 failed!");
    }
    planner.change(dst, 1050);
    if (src.value != 5) {
      throw new RuntimeException("Projection test 2 failed!");
    }
    planner.change(scale, 5);
    for (int i = 0; i < n - 1; i += 1) {
      if (dests.at(i).value != (i + 1) * 5 + 1000) {
        throw new RuntimeException("Projection test 3 failed!");
      }
    }
    planner.change(offset, 2000);
    for (int i = 0; i < n - 1; i += 1) {
      if (dests.at(i).value != (i + 1) * 5 + 2000) {
        throw new RuntimeException("Projection test 4 failed!");
      }
    }
  }

  @Override
  public boolean innerBenchmarkLoop(int innerIterations) {
    chainTest(innerIterations);
    projectionTest(innerIterations);
    return true;
  }

  @Override
  public Object benchmark() {
    throw new UnsupportedOperationException("should not be reached");
  }

  @Override
  public boolean verifyResult(Object result) {
    throw new UnsupportedOperationException("should not be reached");
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("DeltaBlue", new DeltaBlue(), args, 9, 1, 5, 1200);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
