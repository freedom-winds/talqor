# Shared AWFY Python benchmark base class and in-process timing harness.
import statistics
import sys
import time


class Benchmark:
    def inner_benchmark_loop(self, inner_iterations):
        for _ in range(inner_iterations):
            if not self.verify_result(self.benchmark()):
                return False
        return True

    def benchmark(self):
        raise NotImplementedError()

    def verify_result(self, result):
        raise NotImplementedError()


def run_benchmark(
    name,
    bench_cls,
    default_samples=5,
    default_warmup=1,
    default_batch=1,
    default_inner_param=1,
    argv=None,
):
    args = sys.argv if argv is None else argv
    samples = int(args[1]) if len(args) > 1 else default_samples
    warmup = int(args[2]) if len(args) > 2 else default_warmup
    batch = int(args[3]) if len(args) > 3 else default_batch
    inner_param = int(args[4]) if len(args) > 4 else default_inner_param

    if samples < 1 or warmup < 0 or batch < 1 or inner_param < 1:
        sys.stderr.write(f"Invalid AWFY CLI parameters for {name}\n")
        sys.exit(2)

    bench = bench_cls()

    for _ in range(warmup):
        for _ in range(batch):
            if not bench.inner_benchmark_loop(inner_param):
                sys.stderr.write(
                    f"FATAL: Checksum verification failed during warmup in {name}\n"
                )
                sys.exit(1)

    sample_us = []
    for _ in range(samples):
        t0 = time.perf_counter_ns()
        for _ in range(batch):
            if not bench.inner_benchmark_loop(inner_param):
                sys.stderr.write(
                    f"FATAL: Checksum verification failed in {name}\n"
                )
                sys.exit(1)
        t1 = time.perf_counter_ns()
        us_per_iter = ((t1 - t0) / 1000.0) / float(batch)
        sample_us.append(us_per_iter)
        print(f"SAMPLE_US={us_per_iter:.4f}")

    median_us = statistics.median(sample_us)
    print(
        f"RESULT benchmark={name} samples={samples} batch={batch} "
        f"inner={inner_param} median_us={median_us:.4f} verified=true"
    )
