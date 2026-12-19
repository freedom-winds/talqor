package awfy;

public final class Storage extends Harness.Benchmark {
  private int count;

  @Override
  public Object benchmark() {
    Random random = new Random();
    count = 0;
    buildTreeDepth(7, random);
    return count;
  }

  @Override
  public boolean verifyResult(Object result) {
    return 5461 == ((Integer) result).intValue();
  }

  private Object[] buildTreeDepth(int depth, Random random) {
    count += 1;
    if (depth == 1) {
      return new Object[(random.next() % 10) + 1];
    }
    Object[] arr = new Object[4];
    for (int i = 0; i < 4; i += 1) {
      arr[i] = buildTreeDepth(depth - 1, random);
    }
    return arr;
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Storage", new Storage(), args, 9, 1, 50, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
