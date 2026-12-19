package awfy;

public final class Permute extends Harness.Benchmark {
  private int count;
  private int[] v;

  private void permute(int n) {
    count += 1;
    if (n != 0) {
      int n1 = n - 1;
      permute(n1);
      for (int i = n1; i >= 0; i -= 1) {
        swap(n1, i);
        permute(n1);
        swap(n1, i);
      }
    }
  }

  private void swap(int i, int j) {
    int tmp = v[i];
    v[i] = v[j];
    v[j] = tmp;
  }

  @Override
  public Object benchmark() {
    count = 0;
    v = new int[6];
    permute(6);
    return count;
  }

  @Override
  public boolean verifyResult(Object result) {
    return 8660 == ((Integer) result).intValue();
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Permute", new Permute(), args, 9, 1, 100, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
