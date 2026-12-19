package awfy;

import java.util.Arrays;
import java.util.Locale;

public final class Harness {
  public abstract static class Benchmark {
    public abstract Object benchmark();

    public abstract boolean verifyResult(Object result);

    public boolean innerBenchmarkLoop(int innerIterations) {
      for (int i = 0; i < innerIterations; i += 1) {
        if (!verifyResult(benchmark())) {
          return false;
        }
      }
      return true;
    }
  }

  private Harness() {}

  public static int run(
      String name,
      Benchmark bench,
      String[] args,
      int defaultSamples,
      int defaultWarmup,
      int defaultBatch,
      int defaultInnerParam) {
    int samples = (args.length > 0) ? Integer.parseInt(args[0]) : defaultSamples;
    int warmup = (args.length > 1) ? Integer.parseInt(args[1]) : defaultWarmup;
    int batch = (args.length > 2) ? Integer.parseInt(args[2]) : defaultBatch;
    int innerParam = (args.length > 3) ? Integer.parseInt(args[3]) : defaultInnerParam;

    if (samples < 1 || warmup < 0 || batch < 1 || innerParam < 1) {
      System.err.println("Invalid AWFY CLI parameters for " + name);
      return 2;
    }

    for (int w = 0; w < warmup; w += 1) {
      for (int b = 0; b < batch; b += 1) {
        if (!bench.innerBenchmarkLoop(innerParam)) {
          System.err.println("FATAL: Checksum verification failed during warmup in " + name);
          return 1;
        }
      }
    }

    double[] sampleUs = new double[samples];
    for (int s = 0; s < samples; s += 1) {
      long t0 = System.nanoTime();
      for (int b = 0; b < batch; b += 1) {
        if (!bench.innerBenchmarkLoop(innerParam)) {
          System.err.println("FATAL: Checksum verification failed in " + name);
          return 1;
        }
      }
      long t1 = System.nanoTime();
      double usPerIter = ((t1 - t0) / 1000.0) / batch;
      sampleUs[s] = usPerIter;
      System.out.printf(Locale.ROOT, "SAMPLE_US=%.4f%n", usPerIter);
    }

    double[] sorted = Arrays.copyOf(sampleUs, sampleUs.length);
    Arrays.sort(sorted);
    int mid = sorted.length / 2;
    double medianUs = ((sorted.length % 2) == 1)
        ? sorted[mid]
        : 0.5 * (sorted[mid - 1] + sorted[mid]);

    System.out.printf(
        Locale.ROOT,
        "RESULT benchmark=%s samples=%d batch=%d inner=%d median_us=%.4f verified=true%n",
        name, samples, batch, innerParam, medianUs);
    return 0;
  }
}
