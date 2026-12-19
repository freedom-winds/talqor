package awfy;

public final class Mandelbrot extends Harness.Benchmark {
  @Override
  public Object benchmark() {
    return null;
  }

  @Override
  public boolean verifyResult(Object result) {
    return false;
  }

  @Override
  public boolean innerBenchmarkLoop(int innerIterations) {
    return verifyResult(mandelbrot(innerIterations), innerIterations);
  }

  private boolean verifyResult(int result, int innerIterations) {
    if (innerIterations == 500) {
      return result == 191;
    }
    if (innerIterations == 750) {
      return result == 50;
    }
    if (innerIterations == 1) {
      return result == 128;
    }
    System.out.println("No verification result for " + innerIterations + " found");
    System.out.println("Result is: " + result);
    return false;
  }

  private int mandelbrot(int size) {
    int sum = 0;
    int byteAcc = 0;
    int bitNum = 0;

    int y = 0;
    while (y < size) {
      double ci = (2.0 * y / size) - 1.0;
      int x = 0;

      while (x < size) {
        double zr = 0.0;
        double zrzr = 0.0;
        double zi = 0.0;
        double zizi = 0.0;
        double cr = (2.0 * x / size) - 1.5;

        int z = 0;
        boolean notDone = true;
        int escape = 0;
        while (notDone && z < 50) {
          zr = zrzr - zizi + cr;
          zi = (2.0 * zr * zi) + ci;

          zrzr = zr * zr;
          zizi = zi * zi;

          if (zrzr + zizi > 4.0) {
            notDone = false;
            escape = 1;
          }
          z += 1;
        }

        byteAcc = (byteAcc << 1) + escape;
        bitNum += 1;

        if (bitNum == 8) {
          sum ^= byteAcc;
          byteAcc = 0;
          bitNum = 0;
        } else if (x == size - 1) {
          byteAcc <<= (8 - bitNum);
          sum ^= byteAcc;
          byteAcc = 0;
          bitNum = 0;
        }
        x += 1;
      }
      y += 1;
    }
    return sum;
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Mandelbrot", new Mandelbrot(), args, 9, 1, 1, 500);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
