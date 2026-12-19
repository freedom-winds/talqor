'use strict';

class Benchmark {
  benchmark() {
    throw new Error('not implemented');
  }

  verifyResult(_result) {
    throw new Error('not implemented');
  }

  innerBenchmarkLoop(innerIterations) {
    for (let i = 0; i < innerIterations; i += 1) {
      if (!this.verifyResult(this.benchmark())) {
        return false;
      }
    }
    return true;
  }
}

function runBenchmark(name, BenchClass, defaultSamples, defaultWarmup, defaultBatch, defaultInner) {
  const argv = process.argv.slice(2);
  const samples = argv.length > 0 ? parseInt(argv[0], 10) : defaultSamples;
  const warmup = argv.length > 1 ? parseInt(argv[1], 10) : defaultWarmup;
  const batch = argv.length > 2 ? parseInt(argv[2], 10) : defaultBatch;
  const innerParam = argv.length > 3 ? parseInt(argv[3], 10) : defaultInner;

  if (samples < 1 || warmup < 0 || batch < 1 || innerParam < 1) {
    console.error(`Invalid AWFY CLI parameters for ${name}`);
    process.exit(2);
  }

  const bench = new BenchClass();

  for (let w = 0; w < warmup; w += 1) {
    for (let b = 0; b < batch; b += 1) {
      if (!bench.innerBenchmarkLoop(innerParam)) {
        console.error(`FATAL: Checksum verification failed during warmup in ${name}`);
        process.exit(1);
      }
    }
  }

  const sampleUs = [];
  for (let s = 0; s < samples; s += 1) {
    const t0 = process.hrtime.bigint();
    for (let b = 0; b < batch; b += 1) {
      if (!bench.innerBenchmarkLoop(innerParam)) {
        console.error(`FATAL: Checksum verification failed in ${name}`);
        process.exit(1);
      }
    }
    const t1 = process.hrtime.bigint();
    const elapsedNs = Number(t1 - t0);
    const usPerIter = (elapsedNs / 1000.0) / batch;
    sampleUs.push(usPerIter);
    console.log(`SAMPLE_US=${usPerIter.toFixed(4)}`);
  }

  const sorted = sampleUs.slice().sort((a, b) => a - b);
  const mid = sorted.length >> 1;
  const medianUs = (sorted.length & 1) === 1
    ? sorted[mid]
    : 0.5 * (sorted[mid - 1] + sorted[mid]);

  console.log(
    `RESULT benchmark=${name} samples=${samples} batch=${batch} inner=${innerParam} median_us=${medianUs.toFixed(4)} verified=true`
  );
}

module.exports = { Benchmark, runBenchmark };
