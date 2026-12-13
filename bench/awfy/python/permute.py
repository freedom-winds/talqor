# Official AWFY Python Permute benchmark (n = 6, checksum = 8660).
from harness import Benchmark


class Permute(Benchmark):
    def __init__(self):
        self._count = 0
        self._v = None

    def benchmark(self):
        self._count = 0
        self._v = [0] * 6
        self._permute(6)
        return self._count

    def _permute(self, n):
        self._count += 1
        if n != 0:
            n1 = n - 1
            self._permute(n1)
            for i in range(n1, -1, -1):
                self._swap(n1, i)
                self._permute(n1)
                self._swap(n1, i)

    def _swap(self, i, j):
        tmp = self._v[i]
        self._v[i] = self._v[j]
        self._v[j] = tmp

    def verify_result(self, result):
        return result == 8660


# === AWFY HARNESS ===
if __name__ == "__main__":
    from harness import run_benchmark

    run_benchmark("Permute", Permute, 5, 1, 100, 1)
