using System;

namespace Awfy.Benchmarks
{
    public sealed class DeltaBlue : IBenchmark
    {
        private sealed class SomVector<T> where T : class
        {
            private T[] _storage;
            private int _firstIdx;
            private int _lastIdx;

            public SomVector(int size = 0)
            {
                _storage = (size > 0) ? new T[size] : Array.Empty<T>();
            }

            public static SomVector<T> With(T elem)
            {
                SomVector<T> v = new SomVector<T>(1);
                v.Append(elem);
                return v;
            }

            public T At(int idx)
            {
                if (idx < 0 || idx >= _storage.Length)
                {
                    return null;
                }
                return _storage[idx];
            }

            public void Append(T elem)
            {
                if (_storage.Length == 0)
                {
                    _storage = new T[10];
                }
                else if (_lastIdx >= _storage.Length)
                {
                    Array.Resize(ref _storage, _storage.Length * 2);
                }
                _storage[_lastIdx] = elem;
                _lastIdx++;
            }

            public bool IsEmpty => _lastIdx == _firstIdx;
            public int Size => _lastIdx - _firstIdx;

            public T RemoveFirst()
            {
                if (IsEmpty)
                {
                    return null;
                }
                _firstIdx++;
                return _storage[_firstIdx - 1];
            }

            public bool Remove(T obj)
            {
                if (IsEmpty)
                {
                    return false;
                }
                T[] next = new T[_storage.Length];
                int newLast = 0;
                bool found = false;
                for (int i = _firstIdx; i < _lastIdx; i++)
                {
                    T it = _storage[i];
                    if (ReferenceEquals(it, obj))
                    {
                        found = true;
                    }
                    else
                    {
                        next[newLast] = it;
                        newLast++;
                    }
                }
                _storage = next;
                _firstIdx = 0;
                _lastIdx = newLast;
                return found;
            }

            public void ForEach(Action<T> fn)
            {
                for (int i = _firstIdx; i < _lastIdx; i++)
                {
                    fn(_storage[i]);
                }
            }

            public void Sort(Comparison<T> cmp)
            {
                int len = _lastIdx - _firstIdx;
                if (len > 1)
                {
                    Array.Sort(_storage, _firstIdx, len, System.Collections.Generic.Comparer<T>.Create(cmp));
                }
            }
        }

        private enum Sym
        {
            AbsoluteStrongest = 0,
            Required = 1,
            StrongPreferred = 2,
            Preferred = 3,
            StrongDefault = 4,
            Default = 5,
            WeakDefault = 6,
            AbsoluteWeakest = 7,
        }

        private sealed class Strength
        {
            public readonly Sym SymbolicValue;
            public readonly int ArithmeticValue;

            private static readonly Strength[] Table =
            {
                new Strength(Sym.AbsoluteStrongest, -10000),
                new Strength(Sym.Required, -800),
                new Strength(Sym.StrongPreferred, -600),
                new Strength(Sym.Preferred, -400),
                new Strength(Sym.StrongDefault, -200),
                new Strength(Sym.Default, 0),
                new Strength(Sym.WeakDefault, 500),
                new Strength(Sym.AbsoluteWeakest, 10000),
            };

            private Strength(Sym sym, int val)
            {
                SymbolicValue = sym;
                ArithmeticValue = val;
            }

            public bool SameAs(Strength s) => ArithmeticValue == s.ArithmeticValue;
            public bool Stronger(Strength s) => ArithmeticValue < s.ArithmeticValue;
            public bool Weaker(Strength s) => ArithmeticValue > s.ArithmeticValue;
            public Strength Strongest(Strength s) => s.Stronger(this) ? s : this;
            public Strength Weakest(Strength s) => s.Weaker(this) ? s : this;
            public static Strength Of(Sym sym) => Table[(int)sym];
        }

        private enum Direction
        {
            None = 0,
            Forward = 1,
            Backward = 2,
        }

        private sealed class Variable
        {
            public int Value;
            public readonly SomVector<AbstractConstraint> Constraints = new SomVector<AbstractConstraint>(2);
            public AbstractConstraint DeterminedBy;
            public int Mark;
            public Strength WalkStrength = Strength.Of(Sym.AbsoluteWeakest);
            public bool Stay = true;

            public Variable(int v = 0)
            {
                Value = v;
            }

            public void AddConstraint(AbstractConstraint c) => Constraints.Append(c);

            public void RemoveConstraint(AbstractConstraint c)
            {
                Constraints.Remove(c);
                if (ReferenceEquals(DeterminedBy, c))
                {
                    DeterminedBy = null;
                }
            }
        }

        private abstract class AbstractConstraint
        {
            public readonly Strength Strength;

            protected AbstractConstraint(Sym s)
            {
                Strength = Strength.Of(s);
            }

            public virtual bool IsInput() => false;
            public abstract bool IsSatisfied();
            public abstract void AddToGraph();
            public abstract void RemoveFromGraph();
            public abstract void ChooseMethod(int mark);
            public abstract void Execute();
            public abstract void MarkUnsatisfied();
            public abstract Variable GetOutput();
            public abstract void Recalculate();
            public abstract void MarkInputs(int mark);
            public abstract bool InputsKnown(int mark);

            public void AddConstraint(Planner planner)
            {
                AddToGraph();
                planner.IncrementalAdd(this);
            }

            public void DestroyConstraint(Planner planner)
            {
                if (IsSatisfied())
                {
                    planner.IncrementalRemove(this);
                }
                RemoveFromGraph();
            }

            public AbstractConstraint Satisfy(int mark, Planner planner)
            {
                ChooseMethod(mark);
                if (IsSatisfied())
                {
                    MarkInputs(mark);
                    Variable output = GetOutput();
                    AbstractConstraint overridden = output.DeterminedBy;
                    if (overridden != null)
                    {
                        overridden.MarkUnsatisfied();
                    }
                    output.DeterminedBy = this;
                    if (!planner.AddPropagate(this, mark))
                    {
                        throw new InvalidOperationException("Cycle encountered");
                    }
                    output.Mark = mark;
                    return overridden;
                }
                if (Strength.SameAs(Strength.Of(Sym.Required)))
                {
                    throw new InvalidOperationException("Could not satisfy a required constraint");
                }
                return null;
            }
        }

        private sealed class Plan
        {
            private readonly SomVector<AbstractConstraint> _items = new SomVector<AbstractConstraint>(15);

            public void Append(AbstractConstraint c) => _items.Append(c);
            public void Execute() => _items.ForEach(c => c.Execute());
        }

        private sealed class Planner
        {
            private int _currentMark = 1;

            private int NewMark()
            {
                _currentMark++;
                return _currentMark;
            }

            private static void AddConstraintsConsumingTo(Variable v, SomVector<AbstractConstraint> coll)
            {
                AbstractConstraint det = v.DeterminedBy;
                v.Constraints.ForEach(c =>
                {
                    if (!ReferenceEquals(c, det) && c.IsSatisfied())
                    {
                        coll.Append(c);
                    }
                });
            }

            private SomVector<AbstractConstraint> RemovePropagateFrom(Variable output)
            {
                SomVector<AbstractConstraint> unsatisfied = new SomVector<AbstractConstraint>();
                output.DeterminedBy = null;
                output.WalkStrength = Strength.Of(Sym.AbsoluteWeakest);
                output.Stay = true;
                SomVector<Variable> todo = SomVector<Variable>.With(output);
                while (!todo.IsEmpty)
                {
                    Variable v = todo.RemoveFirst();
                    v.Constraints.ForEach(c =>
                    {
                        if (!c.IsSatisfied())
                        {
                            unsatisfied.Append(c);
                        }
                    });
                    AbstractConstraint det = v.DeterminedBy;
                    v.Constraints.ForEach(c =>
                    {
                        if (!ReferenceEquals(c, det) && c.IsSatisfied())
                        {
                            c.Recalculate();
                            todo.Append(c.GetOutput());
                        }
                    });
                }
                unsatisfied.Sort((c1, c2) =>
                {
                    if (c1.Strength.Stronger(c2.Strength)) return -1;
                    if (c2.Strength.Stronger(c1.Strength)) return 1;
                    return 0;
                });
                return unsatisfied;
            }

            private Plan MakePlan(SomVector<AbstractConstraint> sources)
            {
                int mark = NewMark();
                Plan plan = new Plan();
                while (!sources.IsEmpty)
                {
                    AbstractConstraint c = sources.RemoveFirst();
                    if (c.GetOutput().Mark != mark && c.InputsKnown(mark))
                    {
                        plan.Append(c);
                        c.GetOutput().Mark = mark;
                        AddConstraintsConsumingTo(c.GetOutput(), sources);
                    }
                }
                return plan;
            }

            public Variable MakeVar(int val = 0) => new Variable(val);

            public void IncrementalAdd(AbstractConstraint c)
            {
                int mark = NewMark();
                AbstractConstraint overridden = c.Satisfy(mark, this);
                while (overridden != null)
                {
                    overridden = overridden.Satisfy(mark, this);
                }
            }

            public void IncrementalRemove(AbstractConstraint c)
            {
                Variable output = c.GetOutput();
                c.MarkUnsatisfied();
                c.RemoveFromGraph();
                SomVector<AbstractConstraint> unsatisfied = RemovePropagateFrom(output);
                unsatisfied.ForEach(IncrementalAdd);
            }

            public Plan ExtractPlanFromConstraints(SomVector<AbstractConstraint> cs)
            {
                SomVector<AbstractConstraint> sources = new SomVector<AbstractConstraint>();
                cs.ForEach(c =>
                {
                    if (c.IsInput() && c.IsSatisfied())
                    {
                        sources.Append(c);
                    }
                });
                return MakePlan(sources);
            }

            public bool AddPropagate(AbstractConstraint c, int mark)
            {
                SomVector<AbstractConstraint> todo = SomVector<AbstractConstraint>.With(c);
                while (!todo.IsEmpty)
                {
                    AbstractConstraint d = todo.RemoveFirst();
                    if (d.GetOutput().Mark == mark)
                    {
                        IncrementalRemove(c);
                        return false;
                    }
                    d.Recalculate();
                    AddConstraintsConsumingTo(d.GetOutput(), todo);
                }
                return true;
            }

            public void Change(Variable v, int newValue)
            {
                EditConstraint editC = new EditConstraint(v, Sym.Preferred, this);
                SomVector<AbstractConstraint> editV = SomVector<AbstractConstraint>.With(editC);
                Plan plan = ExtractPlanFromConstraints(editV);
                for (int i = 0; i < 10; i++)
                {
                    v.Value = newValue;
                    plan.Execute();
                }
                editC.DestroyConstraint(this);
            }
        }

        private abstract class BinaryConstraint : AbstractConstraint
        {
            protected readonly Variable V1;
            protected readonly Variable V2;
            protected Direction Direction = Direction.None;

            protected static bool IsKnown(Variable v, int mark)
            {
                return v.Mark == mark || v.Stay || v.DeterminedBy == null;
            }

            protected BinaryConstraint(Variable v1, Variable v2, Sym s) : base(s)
            {
                V1 = v1;
                V2 = v2;
            }

            public override bool IsSatisfied() => Direction != Direction.None;

            public override void AddToGraph()
            {
                V1.AddConstraint(this);
                V2.AddConstraint(this);
                Direction = Direction.None;
            }

            public override void RemoveFromGraph()
            {
                if (V1 != null) V1.RemoveConstraint(this);
                if (V2 != null) V2.RemoveConstraint(this);
                Direction = Direction.None;
            }

            public override void ChooseMethod(int mark)
            {
                if (V1.Mark == mark)
                {
                    Direction = (V2.Mark != mark && Strength.Stronger(V2.WalkStrength))
                        ? Direction.Forward
                        : Direction.None;
                    return;
                }
                if (V2.Mark == mark)
                {
                    Direction = (V1.Mark != mark && Strength.Stronger(V1.WalkStrength))
                        ? Direction.Backward
                        : Direction.None;
                    return;
                }
                if (V1.WalkStrength.Weaker(V2.WalkStrength))
                {
                    Direction = Strength.Stronger(V1.WalkStrength) ? Direction.Backward : Direction.None;
                    return;
                }
                Direction = Strength.Stronger(V2.WalkStrength) ? Direction.Forward : Direction.None;
            }

            public override void MarkInputs(int mark)
            {
                if (Direction == Direction.Forward)
                {
                    V1.Mark = mark;
                }
                else
                {
                    V2.Mark = mark;
                }
            }

            public override bool InputsKnown(int mark)
            {
                return IsKnown((Direction == Direction.Forward) ? V1 : V2, mark);
            }

            public override void MarkUnsatisfied() => Direction = Direction.None;

            public override Variable GetOutput() => (Direction == Direction.Forward) ? V2 : V1;

            public override void Recalculate()
            {
                Variable input = (Direction == Direction.Forward) ? V1 : V2;
                Variable output = (Direction == Direction.Forward) ? V2 : V1;
                output.WalkStrength = Strength.Weakest(input.WalkStrength);
                output.Stay = input.Stay;
                if (output.Stay)
                {
                    Execute();
                }
            }
        }

        private abstract class UnaryConstraint : AbstractConstraint
        {
            protected readonly Variable Output;
            protected bool Satisfied;

            protected UnaryConstraint(Variable v, Sym s) : base(s)
            {
                Output = v;
            }

            public override bool IsSatisfied() => Satisfied;

            public override void AddToGraph()
            {
                Output.AddConstraint(this);
                Satisfied = false;
            }

            public override void RemoveFromGraph()
            {
                if (Output != null) Output.RemoveConstraint(this);
                Satisfied = false;
            }

            public override void ChooseMethod(int mark)
            {
                Satisfied = Output.Mark != mark && Strength.Stronger(Output.WalkStrength);
            }

            public override void MarkInputs(int mark) { }
            public override bool InputsKnown(int mark) => true;
            public override void MarkUnsatisfied() => Satisfied = false;
            public override Variable GetOutput() => Output;

            public override void Recalculate()
            {
                Output.WalkStrength = Strength;
                Output.Stay = !IsInput();
                if (Output.Stay)
                {
                    Execute();
                }
            }
        }

        private sealed class EditConstraint : UnaryConstraint
        {
            public EditConstraint(Variable v, Sym s, Planner planner) : base(v, s)
            {
                AddConstraint(planner);
            }

            public override bool IsInput() => true;
            public override void Execute() { }
        }

        private sealed class StayConstraint : UnaryConstraint
        {
            public StayConstraint(Variable v, Sym s, Planner planner) : base(v, s)
            {
                AddConstraint(planner);
            }

            public override void Execute() { }
        }

        private sealed class EqualityConstraint : BinaryConstraint
        {
            public EqualityConstraint(Variable v1, Variable v2, Sym s, Planner planner) : base(v1, v2, s)
            {
                AddConstraint(planner);
            }

            public override void Execute()
            {
                if (Direction == Direction.Forward)
                {
                    V2.Value = V1.Value;
                }
                else
                {
                    V1.Value = V2.Value;
                }
            }
        }

        private sealed class ScaleConstraint : BinaryConstraint
        {
            private readonly Variable _scale;
            private readonly Variable _offset;

            public ScaleConstraint(Variable src, Variable scale, Variable offset, Variable dest, Sym s, Planner planner)
                : base(src, dest, s)
            {
                _scale = scale;
                _offset = offset;
                AddConstraint(planner);
            }

            public override void AddToGraph()
            {
                V1.AddConstraint(this);
                V2.AddConstraint(this);
                _scale.AddConstraint(this);
                _offset.AddConstraint(this);
                Direction = Direction.None;
            }

            public override void RemoveFromGraph()
            {
                if (V1 != null) V1.RemoveConstraint(this);
                if (V2 != null) V2.RemoveConstraint(this);
                if (_scale != null) _scale.RemoveConstraint(this);
                if (_offset != null) _offset.RemoveConstraint(this);
                Direction = Direction.None;
            }

            public override void Execute()
            {
                if (Direction == Direction.Forward)
                {
                    V2.Value = V1.Value * _scale.Value + _offset.Value;
                }
                else
                {
                    V1.Value = (V2.Value - _offset.Value) / _scale.Value;
                }
            }

            public override void MarkInputs(int mark)
            {
                if (Direction == Direction.Forward)
                {
                    V1.Mark = mark;
                }
                else
                {
                    V2.Mark = mark;
                }
                _scale.Mark = mark;
                _offset.Mark = mark;
            }

            public override bool InputsKnown(int mark)
            {
                Variable input = (Direction == Direction.Forward) ? V1 : V2;
                return IsKnown(input, mark) && IsKnown(_scale, mark) && IsKnown(_offset, mark);
            }

            public override void Recalculate()
            {
                Variable input = (Direction == Direction.Forward) ? V1 : V2;
                Variable output = (Direction == Direction.Forward) ? V2 : V1;
                output.WalkStrength = Strength.Weakest(input.WalkStrength);
                output.Stay = input.Stay && _scale.Stay && _offset.Stay;
                if (output.Stay)
                {
                    Execute();
                }
            }
        }

        private static void ChainTest(int n)
        {
            Planner planner = new Planner();
            Variable[] variables = new Variable[n + 1];
            for (int i = 0; i <= n; i++)
            {
                variables[i] = planner.MakeVar();
            }
            for (int i = 0; i < n; i++)
            {
                _ = new EqualityConstraint(variables[i], variables[i + 1], Sym.Required, planner);
            }
            _ = new StayConstraint(variables[n], Sym.StrongDefault, planner);
            EditConstraint editC = new EditConstraint(variables[0], Sym.Preferred, planner);
            SomVector<AbstractConstraint> editV = SomVector<AbstractConstraint>.With(editC);
            Plan plan = planner.ExtractPlanFromConstraints(editV);
            for (int i = 0; i < 100; i++)
            {
                variables[0].Value = i;
                plan.Execute();
                if (variables[n].Value != i)
                {
                    throw new InvalidOperationException("Chain test failed!");
                }
            }
            editC.DestroyConstraint(planner);
        }

        private static void ProjectionTest(int n)
        {
            Planner planner = new Planner();
            SomVector<Variable> dests = new SomVector<Variable>();
            Variable scale = planner.MakeVar(10);
            Variable offset = planner.MakeVar(1000);
            Variable src = null;
            Variable dst = null;
            for (int i = 1; i <= n; i++)
            {
                src = planner.MakeVar(i);
                dst = planner.MakeVar(i);
                dests.Append(dst);
                _ = new StayConstraint(src, Sym.Default, planner);
                _ = new ScaleConstraint(src, scale, offset, dst, Sym.Required, planner);
            }
            planner.Change(src, 17);
            if (dst.Value != 1170)
            {
                throw new InvalidOperationException("Projection test 1 failed!");
            }
            planner.Change(dst, 1050);
            if (src.Value != 5)
            {
                throw new InvalidOperationException("Projection test 2 failed!");
            }
            planner.Change(scale, 5);
            for (int i = 0; i < n - 1; i++)
            {
                if (dests.At(i).Value != (i + 1) * 5 + 1000)
                {
                    throw new InvalidOperationException("Projection test 3 failed!");
                }
            }
            planner.Change(offset, 2000);
            for (int i = 0; i < n - 1; i++)
            {
                if (dests.At(i).Value != (i + 1) * 5 + 2000)
                {
                    throw new InvalidOperationException("Projection test 4 failed!");
                }
            }
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            ChainTest(innerIterations);
            ProjectionTest(innerIterations);
            return true;
        }
    }
}
