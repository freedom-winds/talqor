'use strict';

const { Benchmark, runBenchmark } = require('./harness');

class Sieve extends Benchmark {
  benchmark() {
    const flags = new Array(5000).fill(true);
    return this.sieve(flags, 5000);
  }

  verifyResult(result) {
    return result === 669;
  }

  sieve(flags, size) {
    let primeCount = 0;
    for (let i = 2; i <= size; i += 1) {
      if (flags[i - 1]) {
        primeCount += 1;
        let k = i + i;
        while (k <= size) {
          flags[k - 1] = false;
          k += i;
        }
      }
    }
    return primeCount;
  }
}

// === AWFY HARNESS ===
runBenchmark('Sieve', Sieve, 9, 1, 500, 1);
