'use strict';

const { Benchmark, runBenchmark } = require('./harness');
const { Random } = require('./random');

class Storage extends Benchmark {
  constructor() {
    super();
    this.count = 0;
  }

  benchmark() {
    const random = new Random();
    this.count = 0;
    this.buildTreeDepth(7, random);
    return this.count;
  }

  verifyResult(result) {
    return result === 5461;
  }

  buildTreeDepth(depth, random) {
    this.count += 1;
    if (depth === 1) {
      return new Array((random.next() % 10) + 1);
    }
    const arr = new Array(4);
    for (let i = 0; i < 4; i += 1) {
      arr[i] = this.buildTreeDepth(depth - 1, random);
    }
    return arr;
  }
}

// === AWFY HARNESS ===
runBenchmark('Storage', Storage, 9, 1, 50, 1);
