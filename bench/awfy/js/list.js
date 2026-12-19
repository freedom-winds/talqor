'use strict';

const { Benchmark, runBenchmark } = require('./harness');

class Element {
  constructor(val) {
    this.val = val;
    this.next = null;
  }

  length() {
    if (this.next === null) return 1;
    return 1 + this.next.length();
  }
}

class List extends Benchmark {
  benchmark() {
    const x = this.makeList(15);
    const y = this.makeList(10);
    const z = this.makeList(6);
    const result = this.tail(x, y, z);
    return result.length();
  }

  verifyResult(result) {
    return result === 10;
  }

  makeList(length) {
    if (length === 0) return null;
    const e = new Element(length);
    e.next = this.makeList(length - 1);
    return e;
  }

  isShorterThan(x, y) {
    let xTail = x;
    let yTail = y;
    while (yTail !== null) {
      if (xTail === null) return true;
      xTail = xTail.next;
      yTail = yTail.next;
    }
    return false;
  }

  tail(x, y, z) {
    if (this.isShorterThan(y, x)) {
      return this.tail(
        this.tail(x.next, y, z),
        this.tail(y.next, z, x),
        this.tail(z.next, x, y)
      );
    }
    return z;
  }
}

// === AWFY HARNESS ===
runBenchmark('List', List, 9, 1, 300, 1);
