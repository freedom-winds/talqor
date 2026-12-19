package awfy;

import java.util.Arrays;

public final class Queens extends Harness.Benchmark {
  private boolean[] freeMaxs;
  private boolean[] freeRows;
  private boolean[] freeMins;
  private int[] queenRows;

  private boolean queens() {
    freeRows = new boolean[8];
    Arrays.fill(freeRows, true);
    freeMaxs = new boolean[16];
    Arrays.fill(freeMaxs, true);
    freeMins = new boolean[16];
    Arrays.fill(freeMins, true);
    queenRows = new int[8];
    Arrays.fill(queenRows, -1);

    return placeQueen(0);
  }

  private boolean placeQueen(int c) {
    for (int r = 0; r < 8; r += 1) {
      if (getRowColumn(r, c)) {
        queenRows[r] = c;
        setRowColumn(r, c, false);

        if (c == 7) {
          return true;
        }
        if (placeQueen(c + 1)) {
          return true;
        }
        setRowColumn(r, c, true);
      }
    }
    return false;
  }

  private boolean getRowColumn(int r, int c) {
    return freeRows[r] && freeMaxs[c + r] && freeMins[c - r + 7];
  }

  private void setRowColumn(int r, int c, boolean v) {
    freeRows[r] = v;
    freeMaxs[c + r] = v;
    freeMins[c - r + 7] = v;
  }

  @Override
  public Object benchmark() {
    boolean result = true;
    for (int i = 0; i < 10; i += 1) {
      result = result && queens();
    }
    return result;
  }

  @Override
  public boolean verifyResult(Object result) {
    return ((Boolean) result).booleanValue();
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Queens", new Queens(), args, 9, 1, 160, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
