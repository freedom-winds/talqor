# Official AWFY Python Sieve benchmark (size = 5000, checksum = 669).
from harness import Benchmark


class Sieve(Benchmark):
    def benchmark(self):
        flags = [True] * 5000
        return self._sieve(flags, 5000)

    @staticmethod
    def _sieve(flags, size):
        prime_count = 0

        for i in range(2, size + 1):
            if flags[i - 1]:
                prime_count += 1
                k = i + i
                while k <= size:
                    flags[k - 1] = False
                    k += i

        return prime_count

    def verify_result(self, result):
        return result == 669


# === AWFY HARNESS ===
if __name__ == "__main__":
    from harness import run_benchmark

    run_benchmark("Sieve", Sieve, 5, 1, 500, 1)
