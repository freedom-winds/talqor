package awfy;

public final class Bounce extends Harness.Benchmark {
  private static final class Ball {
    private int x;
    private int y;
    private int xVel;
    private int yVel;

    Ball(Random random) {
      x = random.next() % 500;
      y = random.next() % 500;
      xVel = (random.next() % 300) - 150;
      yVel = (random.next() % 300) - 150;
    }

    boolean bounce() {
      int xLimit = 500;
      int yLimit = 500;
      boolean bounced = false;

      x += xVel;
      y += yVel;
      if (x > xLimit) {
        x = xLimit;
        xVel = -Math.abs(xVel);
        bounced = true;
      }
      if (x < 0) {
        x = 0;
        xVel = Math.abs(xVel);
        bounced = true;
      }
      if (y > yLimit) {
        y = yLimit;
        yVel = -Math.abs(yVel);
        bounced = true;
      }
      if (y < 0) {
        y = 0;
        yVel = Math.abs(yVel);
        bounced = true;
      }
      return bounced;
    }
  }

  @Override
  public Object benchmark() {
    Random random = new Random();
    int ballCount = 100;
    int bounces = 0;

    Ball[] balls = new Ball[ballCount];
    for (int i = 0; i < ballCount; i += 1) {
      balls[i] = new Ball(random);
    }

    for (int j = 0; j < 50; j += 1) {
      for (int i = 0; i < ballCount; i += 1) {
        if (balls[i].bounce()) {
          bounces += 1;
        }
      }
    }
    return bounces;
  }

  @Override
  public boolean verifyResult(Object result) {
    return 1331 == ((Integer) result).intValue();
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Bounce", new Bounce(), args, 9, 1, 500, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
