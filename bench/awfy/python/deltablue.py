# Official AWFY Python DeltaBlue benchmark (constraint solver; inner=1200 -> True).
from abc import abstractmethod
from enum import Enum

from harness import Benchmark

_INITIAL_SIZE = 10


class _Vector:
    def __init__(self, size=0):
        self._storage = None if size == 0 else [None] * size
        self._first_idx = 0
        self._last_idx = 0

    def at(self, idx):
        if self._storage is None or idx >= len(self._storage):
            return None
        return self._storage[idx]

    def append(self, elem):
        if self._storage is None:
            self._storage = [None] * _INITIAL_SIZE
        elif self._last_idx >= len(self._storage):
            new_storage = [None] * (2 * len(self._storage))
            for i in range(len(self._storage)):
                new_storage[i] = self._storage[i]
            self._storage = new_storage
        self._storage[self._last_idx] = elem
        self._last_idx += 1

    def is_empty(self):
        return self._last_idx == self._first_idx

    def for_each(self, fn):
        for i in range(self._first_idx, self._last_idx):
            fn(self._storage[i])

    def remove_first(self):
        if self.is_empty():
            return None
        self._first_idx += 1
        return self._storage[self._first_idx - 1]

    def remove(self, obj):
        if self._storage is None or self.is_empty():
            return False
        new_array = [None] * len(self._storage)
        new_last = 0
        found = False
        for i in range(self._first_idx, self._last_idx):
            it = self._storage[i]
            if it is obj:
                found = True
            else:
                new_array[new_last] = it
                new_last += 1
        self._storage = new_array
        self._first_idx = 0
        self._last_idx = new_last
        return found

    def sort(self, comp):
        if self.size() <= 1:
            return
        sub = self._storage[self._first_idx : self._last_idx]
        for i in range(1, len(sub)):
            key = sub[i]
            j = i - 1
            while j >= 0 and comp(key, sub[j]) < 0:
                sub[j + 1] = sub[j]
                j -= 1
            sub[j + 1] = key
        for i, val in enumerate(sub):
            self._storage[self._first_idx + i] = val

    def size(self):
        return self._last_idx - self._first_idx


def _vector_with(elem):
    v = _Vector(1)
    v.append(elem)
    return v


class _IdEntry:
    def __init__(self, hash_, key, value, next_):
        self.hash = hash_
        self.key = key
        self.value = value
        self.next = next_


class _IdentityDictionary:
    def __init__(self, size=16):
        self._buckets = [None] * size
        self._size = 0

    @staticmethod
    def _hash(key):
        h = key.custom_hash()
        return h ^ (h >> 16)

    def at(self, key):
        hash_ = self._hash(key)
        e = self._buckets[(len(self._buckets) - 1) & hash_]
        while e is not None:
            if e.hash == hash_ and e.key is key:
                return e.value
            e = e.next
        return None

    def at_put(self, key, value):
        hash_ = self._hash(key)
        idx = (len(self._buckets) - 1) & hash_
        cur = self._buckets[idx]
        if cur is None:
            self._buckets[idx] = _IdEntry(hash_, key, value, None)
            self._size += 1
        else:
            while True:
                if cur.hash == hash_ and cur.key is key:
                    cur.value = value
                    return
                if cur.next is None:
                    cur.next = _IdEntry(hash_, key, value, None)
                    self._size += 1
                    break
                cur = cur.next

    def get_keys(self):
        keys = _Vector(self._size)
        for cur in self._buckets:
            while cur is not None:
                keys.append(cur.key)
                cur = cur.next
        return keys


class DeltaBlue(Benchmark):
    def inner_benchmark_loop(self, inner_iterations):
        _Planner.chain_test(inner_iterations)
        _Planner.projection_test(inner_iterations)
        return True

    def benchmark(self):
        raise Exception("should never be reached")

    def verify_result(self, result):
        raise Exception("should never be reached")


class _Plan(_Vector):
    def __init__(self):
        super().__init__(15)

    def execute(self):
        self.for_each(lambda c: c.execute())


class _Planner:
    def __init__(self):
        self._current_mark = 1

    def incremental_add(self, c):
        mark = self._new_mark()
        overridden = c.satisfy(mark, self)
        while overridden is not None:
            overridden = overridden.satisfy(mark, self)

    def incremental_remove(self, c):
        out = c.get_output()
        c.mark_unsatisfied()
        c.remove_from_graph()
        unsatisfied = self._remove_propagate_from(out)
        unsatisfied.for_each(self.incremental_add)

    def extract_plan_from_constraints(self, constraints):
        sources = _Vector()
        constraints.for_each(lambda c: sources.append(c) if (c.is_input() and c.is_satisfied()) else None)
        return self._make_plan(sources)

    def _make_plan(self, sources):
        mark = self._new_mark()
        plan = _Plan()
        todo = sources
        while not todo.is_empty():
            c = todo.remove_first()
            if c.get_output().mark != mark and c.inputs_known(mark):
                plan.append(c)
                c.get_output().mark = mark
                self._add_constraints_consuming_to(c.get_output(), todo)
        return plan

    @staticmethod
    def _add_constraints_consuming_to(v, coll):
        determining_c = v.determined_by
        v.constraints.for_each(
            lambda c: coll.append(c) if (c is not determining_c and c.is_satisfied()) else None
        )

    def add_propagate(self, c, mark):
        todo = _vector_with(c)
        while not todo.is_empty():
            d = todo.remove_first()
            if d.get_output().mark == mark:
                self.incremental_remove(c)
                return False
            d.recalculate()
            self._add_constraints_consuming_to(d.get_output(), todo)
        return True

    def change(self, var, new_value):
        edit_c = _EditConstraint(var, _PREFERRED, self)
        plan = self.extract_plan_from_constraints(_vector_with(edit_c))
        for _ in range(10):
            var.value = new_value
            plan.execute()
        edit_c.destroy_constraint(self)

    @staticmethod
    def _constraints_consuming(v, fn):
        determining_c = v.determined_by
        v.constraints.for_each(lambda c: fn(c) if (c is not determining_c and c.is_satisfied()) else None)

    def _new_mark(self):
        self._current_mark += 1
        return self._current_mark

    def _remove_propagate_from(self, out):
        unsatisfied = _Vector()
        out.determined_by = None
        out.walk_strength = _absolute_weakest
        out.stay = True
        todo = _vector_with(out)
        while not todo.is_empty():
            v = todo.remove_first()
            v.constraints.for_each(lambda c: unsatisfied.append(c) if not c.is_satisfied() else None)

            def recalc(c):
                c.recalculate()
                todo.append(c.get_output())

            self._constraints_consuming(v, recalc)
        unsatisfied.sort(lambda c1, c2: -1 if c1.strength.stronger(c2.strength) else 1)
        return unsatisfied

    @staticmethod
    def chain_test(n):
        planner = _Planner()
        variables = [_Variable() for _ in range(n + 1)]
        for i in range(n):
            _EqualityConstraint(variables[i], variables[i + 1], _REQUIRED, planner)
        _StayConstraint(variables[n], _STRONG_DEFAULT, planner)
        edit_c = _EditConstraint(variables[0], _PREFERRED, planner)
        plan = planner.extract_plan_from_constraints(_vector_with(edit_c))
        for i in range(100):
            variables[0].value = i
            plan.execute()
            if variables[n].value != i:
                raise Exception("Chain test failed!")
        edit_c.destroy_constraint(planner)

    @staticmethod
    def projection_test(n):
        planner = _Planner()
        dests = _Vector()
        scale = _Variable(10)
        offset = _Variable(1000)
        src = dst = None
        for i in range(1, n + 1):
            src = _Variable(i)
            dst = _Variable(i)
            dests.append(dst)
            _StayConstraint(src, _DEFAULT, planner)
            _ScaleConstraint(src, scale, offset, dst, _REQUIRED, planner)
        planner.change(src, 17)
        if dst.value != 1170:
            raise Exception("Projection test 1 failed!")
        planner.change(dst, 1050)
        if src.value != 5:
            raise Exception("Projection test 2 failed!")
        planner.change(scale, 5)
        for i in range(n - 1):
            if dests.at(i).value != (i + 1) * 5 + 1000:
                raise Exception("Projection test 3 failed!")
        planner.change(offset, 2000)
        for i in range(n - 1):
            if dests.at(i).value != (i + 1) * 5 + 2000:
                raise Exception("Projection test 4 failed!")


class _Sym:
    def __init__(self, hash_):
        self._hash = hash_

    def custom_hash(self):
        return self._hash


_ABSOLUTE_STRONGEST = _Sym(0)
_REQUIRED = _Sym(1)
_STRONG_PREFERRED = _Sym(2)
_PREFERRED = _Sym(3)
_STRONG_DEFAULT = _Sym(4)
_DEFAULT = _Sym(5)
_WEAK_DEFAULT = _Sym(6)
_ABSOLUTE_WEAKEST = _Sym(7)


class _Strength:
    def __init__(self, sym):
        self.arithmetic_value = _strength_table.at(sym)

    def same_as(self, s):
        return self.arithmetic_value == s.arithmetic_value

    def stronger(self, s):
        return self.arithmetic_value < s.arithmetic_value

    def weaker(self, s):
        return self.arithmetic_value > s.arithmetic_value

    def weakest(self, s):
        return s if s.weaker(self) else self

    @staticmethod
    def of(sym):
        return _strength_constant.at(sym)


_strength_table = _IdentityDictionary()
for _sym, _val in (
    (_ABSOLUTE_STRONGEST, -10000),
    (_REQUIRED, -800),
    (_STRONG_PREFERRED, -600),
    (_PREFERRED, -400),
    (_STRONG_DEFAULT, -200),
    (_DEFAULT, 0),
    (_WEAK_DEFAULT, 500),
    (_ABSOLUTE_WEAKEST, 10000),
):
    _strength_table.at_put(_sym, _val)

_strength_constant = _IdentityDictionary()
_strength_table.get_keys().for_each(lambda k: _strength_constant.at_put(k, _Strength(k)))
_absolute_weakest = _Strength.of(_ABSOLUTE_WEAKEST)
_required = _Strength.of(_REQUIRED)


class _Direction(Enum):
    FORWARD = 1
    BACKWARD = 2


class _AbstractConstraint:
    def __init__(self, strength):
        self.strength = _Strength.of(strength)

    def is_input(self):
        return False

    @abstractmethod
    def is_satisfied(self):
        pass

    def add_constraint(self, planner):
        self.add_to_graph()
        planner.incremental_add(self)

    @abstractmethod
    def add_to_graph(self):
        pass

    def destroy_constraint(self, planner):
        if self.is_satisfied():
            planner.incremental_remove(self)
        self.remove_from_graph()

    @abstractmethod
    def remove_from_graph(self):
        pass

    @abstractmethod
    def choose_method(self, mark):
        pass

    @abstractmethod
    def execute(self):
        pass

    @abstractmethod
    def inputs_do(self, fn):
        pass

    @abstractmethod
    def inputs_has_one(self, fn):
        pass

    def inputs_known(self, mark):
        return not self.inputs_has_one(
            lambda v: not (v.mark == mark or v.stay or v.determined_by is None)
        )

    @abstractmethod
    def mark_unsatisfied(self):
        pass

    @abstractmethod
    def get_output(self):
        pass

    @abstractmethod
    def recalculate(self):
        pass

    def satisfy(self, mark, planner):
        self.choose_method(mark)
        if self.is_satisfied():
            def each(input_):
                input_.mark = mark

            self.inputs_do(each)
            out = self.get_output()
            overridden = out.determined_by
            if overridden is not None:
                overridden.mark_unsatisfied()
            out.determined_by = self
            if not planner.add_propagate(self, mark):
                raise Exception("Cycle encountered")
            out.mark = mark
            return overridden
        if self.strength.same_as(_required):
            raise Exception("Could not satisfy a required constraint")
        return None


class _BinaryConstraint(_AbstractConstraint):
    def __init__(self, var1, var2, strength, _planner):
        super().__init__(strength)
        self._v1 = var1
        self._v2 = var2
        self._direction = None

    def is_satisfied(self):
        return self._direction is not None

    def add_to_graph(self):
        self._v1.add_constraint(self)
        self._v2.add_constraint(self)
        self._direction = None

    def remove_from_graph(self):
        if self._v1 is not None:
            self._v1.remove_constraint(self)
        if self._v2 is not None:
            self._v2.remove_constraint(self)
        self._direction = None

    def choose_method(self, mark):
        if self._v1.mark == mark:
            self._direction = (
                _Direction.FORWARD
                if (self._v2.mark != mark and self.strength.stronger(self._v2.walk_strength))
                else None
            )
            return self._direction
        if self._v2.mark == mark:
            self._direction = (
                _Direction.BACKWARD
                if (self._v1.mark != mark and self.strength.stronger(self._v1.walk_strength))
                else None
            )
            return self._direction
        if self._v1.walk_strength.weaker(self._v2.walk_strength):
            self._direction = (
                _Direction.BACKWARD if self.strength.stronger(self._v1.walk_strength) else None
            )
            return self._direction
        self._direction = (
            _Direction.FORWARD if self.strength.stronger(self._v2.walk_strength) else None
        )
        return self._direction

    def inputs_do(self, fn):
        fn(self._v1 if self._direction is _Direction.FORWARD else self._v2)

    def inputs_has_one(self, fn):
        return fn(self._v1 if self._direction is _Direction.FORWARD else self._v2)

    def mark_unsatisfied(self):
        self._direction = None

    def get_output(self):
        return self._v2 if self._direction is _Direction.FORWARD else self._v1

    def recalculate(self):
        if self._direction is _Direction.FORWARD:
            input_, output = self._v1, self._v2
        else:
            input_, output = self._v2, self._v1
        output.walk_strength = self.strength.weakest(input_.walk_strength)
        output.stay = input_.stay
        if output.stay:
            self.execute()


class _UnaryConstraint(_AbstractConstraint):
    def __init__(self, v, strength, planner):
        super().__init__(strength)
        self._output = v
        self._satisfied = False
        self.add_constraint(planner)

    def is_satisfied(self):
        return self._satisfied

    def add_to_graph(self):
        self._output.add_constraint(self)
        self._satisfied = False

    def remove_from_graph(self):
        if self._output is not None:
            self._output.remove_constraint(self)
        self._satisfied = False

    def choose_method(self, mark):
        self._satisfied = self._output.mark != mark and self.strength.stronger(
            self._output.walk_strength
        )

    @abstractmethod
    def execute(self):
        pass

    def inputs_do(self, fn):
        pass

    def inputs_has_one(self, fn):
        return False

    def mark_unsatisfied(self):
        self._satisfied = False

    def get_output(self):
        return self._output

    def recalculate(self):
        self._output.walk_strength = self.strength
        self._output.stay = not self.is_input()
        if self._output.stay:
            self.execute()


class _EditConstraint(_UnaryConstraint):
    def is_input(self):
        return True

    def execute(self):
        pass


class _EqualityConstraint(_BinaryConstraint):
    def __init__(self, var1, var2, strength, planner):
        super().__init__(var1, var2, strength, planner)
        self.add_constraint(planner)

    def execute(self):
        if self._direction is _Direction.FORWARD:
            self._v2.value = self._v1.value
        else:
            self._v1.value = self._v2.value


class _ScaleConstraint(_BinaryConstraint):
    def __init__(self, src, scale, offset, dest, strength, planner):
        super().__init__(src, dest, strength, planner)
        self._scale = scale
        self._offset = offset
        self.add_constraint(planner)

    def add_to_graph(self):
        self._v1.add_constraint(self)
        self._v2.add_constraint(self)
        self._scale.add_constraint(self)
        self._offset.add_constraint(self)
        self._direction = None

    def remove_from_graph(self):
        if self._v1 is not None:
            self._v1.remove_constraint(self)
        if self._v2 is not None:
            self._v2.remove_constraint(self)
        if self._scale is not None:
            self._scale.remove_constraint(self)
        if self._offset is not None:
            self._offset.remove_constraint(self)
        self._direction = None

    def execute(self):
        if self._direction is _Direction.FORWARD:
            self._v2.value = self._v1.value * self._scale.value + self._offset.value
        else:
            self._v1.value = (self._v2.value - self._offset.value) // self._scale.value

    def inputs_do(self, fn):
        if self._direction is _Direction.FORWARD:
            fn(self._v1)
        else:
            fn(self._v2)
        fn(self._scale)
        fn(self._offset)

    def inputs_has_one(self, fn):
        src = self._v1 if self._direction is _Direction.FORWARD else self._v2
        return fn(src) or fn(self._scale) or fn(self._offset)

    def recalculate(self):
        if self._direction is _Direction.FORWARD:
            input_, output = self._v1, self._v2
        else:
            output, input_ = self._v1, self._v2
        output.walk_strength = self.strength.weakest(input_.walk_strength)
        output.stay = input_.stay and self._scale.stay and self._offset.stay
        if output.stay:
            self.execute()


class _StayConstraint(_UnaryConstraint):
    def execute(self):
        pass


class _Variable:
    def __init__(self, value=0):
        self.value = value
        self.constraints = _Vector(2)
        self.determined_by = None
        self.mark = 0
        self.walk_strength = _absolute_weakest
        self.stay = True

    def add_constraint(self, c):
        self.constraints.append(c)

    def remove_constraint(self, c):
        self.constraints.remove(c)
        if self.determined_by is c:
            self.determined_by = None


# === AWFY HARNESS ===
if __name__ == "__main__":
    from harness import run_benchmark

    run_benchmark("DeltaBlue", DeltaBlue, 5, 1, 5, 1200)
