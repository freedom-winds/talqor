# Official AWFY Python Mandelbrot benchmark (size = 500, checksum = 191).
from harness import Benchmark


class Mandelbrot(Benchmark):
    def inner_benchmark_loop(self, inner_iterations):
        return self._verify_result(
            self._mandelbrot(inner_iterations), inner_iterations
        )

    def benchmark(self):
        raise Exception("Should never be reached")

    def verify_result(self, result):
        raise Exception("Should never be reached")

    @staticmethod
    def _verify_result(result, inner_iterations):
        if inner_iterations == 500:
            return result == 191
        if inner_iterations == 750:
            return result == 50
        if inner_iterations == 1:
            return result == 128

        print("No verification result for " + str(inner_iterations) + " found")
        print("Result is: " + str(result))
        return False

    @staticmethod
    def _mandelbrot(size):
        _sum = 0
        byte_acc = 0
        bit_num = 0

        y = 0

        while y < size:
            ci = (2.0 * y / size) - 1.0
            x = 0

            while x < size:
                zr = 0.0
                zrzr = 0.0
                zi = 0.0
                zizi = 0.0
                cr = (2.0 * x / size) - 1.5

                z = 0
                not_done = True
                escape = 0
                while not_done and z < 50:
                    zr = zrzr - zizi + cr
                    zi = 2.0 * zr * zi + ci

                    # preserve recalculation
                    zrzr = zr * zr
                    zizi = zi * zi

                    if zrzr + zizi > 4.0:
                        not_done = False
                        escape = 1
                    z += 1

                byte_acc = (byte_acc << 1) + escape
                bit_num += 1

                if bit_num == 8:
                    _sum ^= byte_acc
                    byte_acc = 0
                    bit_num = 0
                elif x == size - 1:
                    byte_acc <<= 8 - bit_num
                    _sum ^= byte_acc
                    byte_acc = 0
                    bit_num = 0
                x += 1
            y += 1

        return _sum


# === AWFY HARNESS ===
if __name__ == "__main__":
    from harness import run_benchmark

    run_benchmark("Mandelbrot", Mandelbrot, 5, 1, 1, 500)
