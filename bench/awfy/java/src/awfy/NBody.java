package awfy;

public final class NBody extends Harness.Benchmark {
  private static final class Body {
    private static final double PI = 3.141592653589793;
    private static final double SOLAR_MASS = 4.0 * PI * PI;
    private static final double DAYS_PER_YEAR = 365.24;

    private double x;
    private double y;
    private double z;
    private double vx;
    private double vy;
    private double vz;
    private final double mass;

    private Body(double x, double y, double z, double vx, double vy, double vz, double mass) {
      this.x = x;
      this.y = y;
      this.z = z;
      this.vx = vx * DAYS_PER_YEAR;
      this.vy = vy * DAYS_PER_YEAR;
      this.vz = vz * DAYS_PER_YEAR;
      this.mass = mass * SOLAR_MASS;
    }

    double getX() { return x; }
    double getY() { return y; }
    double getZ() { return z; }

    double getVX() { return vx; }
    double getVY() { return vy; }
    double getVZ() { return vz; }

    double getMass() { return mass; }

    void setX(double v) { x = v; }
    void setY(double v) { y = v; }
    void setZ(double v) { z = v; }

    void setVX(double v) { vx = v; }
    void setVY(double v) { vy = v; }
    void setVZ(double v) { vz = v; }

    void offsetMomentum(double px, double py, double pz) {
      vx = -(px / SOLAR_MASS);
      vy = -(py / SOLAR_MASS);
      vz = -(pz / SOLAR_MASS);
    }

    static Body jupiter() {
      return new Body(
          4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
          1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05,
          9.54791938424326609e-04);
    }

    static Body saturn() {
      return new Body(
          8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
          -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05,
          2.85885980666130812e-04);
    }

    static Body uranus() {
      return new Body(
          1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
          2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05,
          4.36624404335156298e-05);
    }

    static Body neptune() {
      return new Body(
          1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
          2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05,
          5.15138902046611451e-05);
    }

    static Body sun() {
      return new Body(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0);
    }
  }

  private static final class NBodySystem {
    private final Body[] bodies;

    NBodySystem() {
      bodies = createBodies();
    }

    private Body[] createBodies() {
      Body[] b = new Body[] {
          Body.sun(), Body.jupiter(), Body.saturn(), Body.uranus(), Body.neptune()
      };
      double px = 0.0;
      double py = 0.0;
      double pz = 0.0;
      for (int i = 0; i < b.length; i += 1) {
        px += b[i].getVX() * b[i].getMass();
        py += b[i].getVY() * b[i].getMass();
        pz += b[i].getVZ() * b[i].getMass();
      }
      b[0].offsetMomentum(px, py, pz);
      return b;
    }

    void advance(double dt) {
      for (int i = 0; i < bodies.length; i += 1) {
        Body iBody = bodies[i];
        for (int j = i + 1; j < bodies.length; j += 1) {
          Body jBody = bodies[j];
          double dx = iBody.getX() - jBody.getX();
          double dy = iBody.getY() - jBody.getY();
          double dz = iBody.getZ() - jBody.getZ();

          double dSquared = (dx * dx) + (dy * dy) + (dz * dz);
          double distance = Math.sqrt(dSquared);
          double mag = dt / (dSquared * distance);

          iBody.setVX(iBody.getVX() - (dx * jBody.getMass() * mag));
          iBody.setVY(iBody.getVY() - (dy * jBody.getMass() * mag));
          iBody.setVZ(iBody.getVZ() - (dz * jBody.getMass() * mag));

          jBody.setVX(jBody.getVX() + (dx * iBody.getMass() * mag));
          jBody.setVY(jBody.getVY() + (dy * iBody.getMass() * mag));
          jBody.setVZ(jBody.getVZ() + (dz * iBody.getMass() * mag));
        }
      }

      for (int i = 0; i < bodies.length; i += 1) {
        Body body = bodies[i];
        body.setX(body.getX() + (dt * body.getVX()));
        body.setY(body.getY() + (dt * body.getVY()));
        body.setZ(body.getZ() + (dt * body.getVZ()));
      }
    }

    double energy() {
      double e = 0.0;
      for (int i = 0; i < bodies.length; i += 1) {
        Body iBody = bodies[i];
        e += 0.5 * iBody.getMass() *
            ((iBody.getVX() * iBody.getVX()) + (iBody.getVY() * iBody.getVY()) +
             (iBody.getVZ() * iBody.getVZ()));

        for (int j = i + 1; j < bodies.length; j += 1) {
          Body jBody = bodies[j];
          double dx = iBody.getX() - jBody.getX();
          double dy = iBody.getY() - jBody.getY();
          double dz = iBody.getZ() - jBody.getZ();

          double distance = Math.sqrt((dx * dx) + (dy * dy) + (dz * dz));
          e -= (iBody.getMass() * jBody.getMass()) / distance;
        }
      }
      return e;
    }
  }

  private boolean verifyResult(double result, int innerIterations) {
    if (innerIterations == 1) {
      return Math.abs(result - (-0.16907495402506745)) < 1e-12;
    }
    if (innerIterations == 1000) {
      return Math.abs(result - (-0.169087605234606)) < 1e-12;
    }
    if (innerIterations == 2500) {
      return Math.abs(result - (-0.16904494640912998)) < 1e-12;
    }
    if (innerIterations == 6000) {
      return Math.abs(result - (-0.16906451438666262)) < 1e-12;
    }
    if (innerIterations == 15000) {
      return Math.abs(result - (-0.169057006678299)) < 1e-12;
    }
    if (innerIterations == 40000) {
      return Math.abs(result - (-0.16905240492390325)) < 1e-12;
    }
    if (innerIterations == 100000) {
      return Math.abs(result - (-0.16907985939165887)) < 1e-12;
    }
    if (innerIterations == 250000) {
      return Math.abs(result - (-0.1690859889909308)) < 1e-12;
    }
    if (innerIterations == 600000) {
      return Math.abs(result - (-0.16909732952327347)) < 1e-12;
    }
    if (innerIterations == 1500000) {
      return Math.abs(result - (-0.1690571525383204)) < 1e-12;
    }
    if (innerIterations == 4000000) {
      return Math.abs(result - (-0.1690492626284344)) < 1e-12;
    }
    if (innerIterations == 10000000) {
      return Math.abs(result - (-0.1690778416543499)) < 1e-12;
    }
    if (innerIterations == 16000000) {
      return Math.abs(result - (-0.1690175726653723)) < 1e-12;
    }
    System.out.println("No verification result for " + innerIterations + " found");
    System.out.println("Result is: " + result);
    return false;
  }

  @Override
  public boolean innerBenchmarkLoop(int innerIterations) {
    NBodySystem system = new NBodySystem();
    for (int i = 0; i < innerIterations; i += 1) {
      system.advance(0.01);
    }
    return verifyResult(system.energy(), innerIterations);
  }

  @Override
  public Object benchmark() {
    throw new RuntimeException("Should never be reached");
  }

  @Override
  public boolean verifyResult(Object result) {
    throw new RuntimeException("Should never be reached");
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("NBody", new NBody(), args, 9, 1, 1, 100000);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
