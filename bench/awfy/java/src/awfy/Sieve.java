package awfy;

import java.util.Arrays;

public final class Sieve extends Harness.Benchmark {
  @Override
  public Object benchmark() {
    boolean[] flags = new boolean[5000];
    Arrays.fill(flags, true);
    return sieve(flags, 5000);
  }

  @Override
  public boolean verifyResult(Object result) {
    return 669 == ((Integer) result).intValue();
  }

  private int sieve(boolean[] flags, int size) {
    int primeCount = 0;
    for (int i = 2; i <= size; i += 1) {
      if (flags[i - 1]) {
        primeCount += 1;
        int k = i + i;
        while (k <= size) {
          flags[k - 1] = false;
          k += i;
        }
      }
    }
    return primeCount;
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Sieve", new Sieve(), args, 9, 1, 500, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
