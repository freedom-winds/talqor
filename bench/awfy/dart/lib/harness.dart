import 'dart:io';

abstract class Benchmark {
  Object? benchmark();

  bool verifyResult(Object? result);

  bool innerBenchmarkLoop(int innerIterations) {
    for (int i = 0; i < innerIterations; i += 1) {
      if (!verifyResult(benchmark())) {
        return false;
      }
    }
    return true;
  }
}

int runBenchmark(
  String name,
  Benchmark bench,
  List<String> args,
  int defaultSamples,
  int defaultWarmup,
  int defaultBatch,
  int defaultInnerParam,
) {
  final int samples = (args.isNotEmpty) ? int.parse(args[0]) : defaultSamples;
  final int warmup = (args.length > 1) ? int.parse(args[1]) : defaultWarmup;
  final int batch = (args.length > 2) ? int.parse(args[2]) : defaultBatch;
  final int innerParam =
      (args.length > 3) ? int.parse(args[3]) : defaultInnerParam;

  if (samples < 1 || warmup < 0 || batch < 1 || innerParam < 1) {
    stderr.writeln('Invalid AWFY CLI parameters for $name');
    return 2;
  }

  for (int w = 0; w < warmup; w += 1) {
    for (int b = 0; b < batch; b += 1) {
      if (!bench.innerBenchmarkLoop(innerParam)) {
        stderr.writeln(
          'FATAL: Checksum verification failed during warmup in $name',
        );
        return 1;
      }
    }
  }

  final List<double> sampleUs = List<double>.filled(samples, 0.0);
  final Stopwatch sw = Stopwatch()..start();
  final double ticksToUs = 1000000.0 / sw.frequency;

  for (int s = 0; s < samples; s += 1) {
    final int t0 = sw.elapsedTicks;
    for (int b = 0; b < batch; b += 1) {
      if (!bench.innerBenchmarkLoop(innerParam)) {
        stderr.writeln('FATAL: Checksum verification failed in $name');
        return 1;
      }
    }
    final int t1 = sw.elapsedTicks;
    final double usPerIter = ((t1 - t0) * ticksToUs) / batch;
    sampleUs[s] = usPerIter;
    stdout.writeln('SAMPLE_US=${usPerIter.toStringAsFixed(4)}');
  }

  final List<double> sorted = List<double>.from(sampleUs)..sort();
  final int mid = sorted.length ~/ 2;
  final double medianUs = (sorted.length.isOdd)
      ? sorted[mid]
      : 0.5 * (sorted[mid - 1] + sorted[mid]);

  stdout.writeln(
    'RESULT benchmark=$name samples=$samples batch=$batch inner=$innerParam '
    'median_us=${medianUs.toStringAsFixed(4)} verified=true',
  );
  return 0;
}
