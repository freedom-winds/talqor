package awfy;

import java.util.ArrayList;
import java.util.List;

public final class CD extends Harness.Benchmark {
  private static final double MIN_X = 0.0;
  private static final double MIN_Y = 0.0;
  private static final double MAX_X = 1000.0;
  private static final double MAX_Y = 1000.0;
  private static final double MIN_Z = 0.0;
  private static final double MAX_Z = 10.0;
  private static final double PROXIMITY_RADIUS = 1.0;
  private static final double GOOD_VOXEL_SIZE = PROXIMITY_RADIUS * 2.0;

  private static int compareNumbers(double a, double b) {
    if (a == b) {
      return 0;
    }
    if (a < b) {
      return -1;
    }
    if (a > b) {
      return 1;
    }
    return (a == a) ? 1 : -1;
  }

  private static final class Vector2D implements Comparable<Vector2D> {
    final double x;
    final double y;

    Vector2D(double x, double y) {
      this.x = x;
      this.y = y;
    }

    Vector2D plus(Vector2D other) {
      return new Vector2D(x + other.x, y + other.y);
    }

    Vector2D minus(Vector2D other) {
      return new Vector2D(x - other.x, y - other.y);
    }

    @Override
    public int compareTo(Vector2D other) {
      int res = compareNumbers(x, other.x);
      if (res != 0) {
        return res;
      }
      return compareNumbers(y, other.y);
    }
  }

  private static final class Vector3D {
    final double x;
    final double y;
    final double z;

    Vector3D(double x, double y, double z) {
      this.x = x;
      this.y = y;
      this.z = z;
    }

    Vector3D plus(Vector3D other) {
      return new Vector3D(x + other.x, y + other.y, z + other.z);
    }

    Vector3D minus(Vector3D other) {
      return new Vector3D(x - other.x, y - other.y, z - other.z);
    }

    double dot(Vector3D other) {
      return x * other.x + y * other.y + z * other.z;
    }

    double squaredMagnitude() {
      return dot(this);
    }

    double magnitude() {
      return Math.sqrt(squaredMagnitude());
    }

    Vector3D times(double amount) {
      return new Vector3D(x * amount, y * amount, z * amount);
    }
  }

  private static final Vector2D HORIZONTAL = new Vector2D(GOOD_VOXEL_SIZE, 0.0);
  private static final Vector2D VERTICAL = new Vector2D(0.0, GOOD_VOXEL_SIZE);

  private enum Color {
    RED,
    BLACK
  }

  private interface EntryVisitor<K, V> {
    void apply(K key, V value);
  }

  private static final class RedBlackTree<K extends Comparable<K>, V> {
    private static final class Node<K, V> {
      final K key;
      V value;
      Node<K, V> left;
      Node<K, V> right;
      Node<K, V> parent;
      Color color = Color.RED;

      Node(K k, V v) {
        this.key = k;
        this.value = v;
      }
    }

    private static final class InsertResult<K, V> {
      final boolean isNewEntry;
      final Node<K, V> newNode;
      final V oldValue;

      InsertResult(boolean isNewEntry, Node<K, V> newNode, V oldValue) {
        this.isNewEntry = isNewEntry;
        this.newNode = newNode;
        this.oldValue = oldValue;
      }
    }

    private Node<K, V> root;

    private static <K, V> Node<K, V> treeMinimum(Node<K, V> x) {
      Node<K, V> current = x;
      while (current.left != null) {
        current = current.left;
      }
      return current;
    }

    private static <K, V> Node<K, V> successor(Node<K, V> x) {
      if (x.right != null) {
        return treeMinimum(x.right);
      }
      Node<K, V> y = x.parent;
      while (y != null && x == y.right) {
        x = y;
        y = y.parent;
      }
      return y;
    }

    private Node<K, V> findNode(K key) {
      Node<K, V> current = root;
      while (current != null) {
        int cmp = key.compareTo(current.key);
        if (cmp == 0) {
          return current;
        }
        current = (cmp < 0) ? current.left : current.right;
      }
      return null;
    }

    private InsertResult<K, V> treeInsert(K key, V value) {
      Node<K, V> y = null;
      Node<K, V> x = root;
      while (x != null) {
        y = x;
        int cmp = key.compareTo(x.key);
        if (cmp < 0) {
          x = x.left;
        } else if (cmp > 0) {
          x = x.right;
        } else {
          V oldVal = x.value;
          x.value = value;
          return new InsertResult<K, V>(false, null, oldVal);
        }
      }
      Node<K, V> z = new Node<K, V>(key, value);
      z.parent = y;
      if (y == null) {
        root = z;
      } else if (key.compareTo(y.key) < 0) {
        y.left = z;
      } else {
        y.right = z;
      }
      return new InsertResult<K, V>(true, z, null);
    }

    private void leftRotate(Node<K, V> x) {
      Node<K, V> y = x.right;
      x.right = y.left;
      if (y.left != null) {
        y.left.parent = x;
      }
      y.parent = x.parent;
      if (x.parent == null) {
        root = y;
      } else if (x == x.parent.left) {
        x.parent.left = y;
      } else {
        x.parent.right = y;
      }
      y.left = x;
      x.parent = y;
    }

    private void rightRotate(Node<K, V> y) {
      Node<K, V> x = y.left;
      y.left = x.right;
      if (x.right != null) {
        x.right.parent = y;
      }
      x.parent = y.parent;
      if (y.parent == null) {
        root = x;
      } else if (y == y.parent.left) {
        y.parent.left = x;
      } else {
        y.parent.right = x;
      }
      x.right = y;
      y.parent = x;
    }

    private void removeFixup(Node<K, V> x, Node<K, V> xParent) {
      while (x != root && (x == null || x.color == Color.BLACK)) {
        if (x == xParent.left) {
          Node<K, V> w = xParent.right;
          if (w.color == Color.RED) {
            w.color = Color.BLACK;
            xParent.color = Color.RED;
            leftRotate(xParent);
            w = xParent.right;
          }
          if ((w.left == null || w.left.color == Color.BLACK)
              && (w.right == null || w.right.color == Color.BLACK)) {
            w.color = Color.RED;
            x = xParent;
            xParent = x.parent;
          } else {
            if (w.right == null || w.right.color == Color.BLACK) {
              w.left.color = Color.BLACK;
              w.color = Color.RED;
              rightRotate(w);
              w = xParent.right;
            }
            w.color = xParent.color;
            xParent.color = Color.BLACK;
            if (w.right != null) {
              w.right.color = Color.BLACK;
            }
            leftRotate(xParent);
            x = root;
            xParent = x.parent;
          }
        } else {
          Node<K, V> w = xParent.left;
          if (w.color == Color.RED) {
            w.color = Color.BLACK;
            xParent.color = Color.RED;
            rightRotate(xParent);
            w = xParent.left;
          }
          if ((w.right == null || w.right.color == Color.BLACK)
              && (w.left == null || w.left.color == Color.BLACK)) {
            w.color = Color.RED;
            x = xParent;
            xParent = x.parent;
          } else {
            if (w.left == null || w.left.color == Color.BLACK) {
              w.right.color = Color.BLACK;
              w.color = Color.RED;
              leftRotate(w);
              w = xParent.left;
            }
            w.color = xParent.color;
            xParent.color = Color.BLACK;
            if (w.left != null) {
              w.left.color = Color.BLACK;
            }
            rightRotate(xParent);
            x = root;
            xParent = x.parent;
          }
        }
      }
      if (x != null) {
        x.color = Color.BLACK;
      }
    }

    V put(K key, V value) {
      InsertResult<K, V> res = treeInsert(key, value);
      if (!res.isNewEntry) {
        return res.oldValue;
      }
      Node<K, V> x = res.newNode;
      while (x != root && x.parent.color == Color.RED) {
        if (x.parent == x.parent.parent.left) {
          Node<K, V> y = x.parent.parent.right;
          if (y != null && y.color == Color.RED) {
            x.parent.color = Color.BLACK;
            y.color = Color.BLACK;
            x.parent.parent.color = Color.RED;
            x = x.parent.parent;
          } else {
            if (x == x.parent.right) {
              x = x.parent;
              leftRotate(x);
            }
            x.parent.color = Color.BLACK;
            x.parent.parent.color = Color.RED;
            rightRotate(x.parent.parent);
          }
        } else {
          Node<K, V> y = x.parent.parent.left;
          if (y != null && y.color == Color.RED) {
            x.parent.color = Color.BLACK;
            y.color = Color.BLACK;
            x.parent.parent.color = Color.RED;
            x = x.parent.parent;
          } else {
            if (x == x.parent.left) {
              x = x.parent;
              rightRotate(x);
            }
            x.parent.color = Color.BLACK;
            x.parent.parent.color = Color.RED;
            leftRotate(x.parent.parent);
          }
        }
      }
      root.color = Color.BLACK;
      return null;
    }

    V remove(K key) {
      Node<K, V> z = findNode(key);
      if (z == null) {
        return null;
      }
      Node<K, V> y = (z.left == null || z.right == null) ? z : successor(z);
      Node<K, V> x = (y.left != null) ? y.left : y.right;
      Node<K, V> xParent;
      if (x != null) {
        x.parent = y.parent;
        xParent = x.parent;
      } else {
        xParent = y.parent;
      }
      if (y.parent == null) {
        root = x;
      } else if (y == y.parent.left) {
        y.parent.left = x;
      } else {
        y.parent.right = x;
      }
      if (y != z) {
        if (y.color == Color.BLACK) {
          removeFixup(x, xParent);
        }
        y.parent = z.parent;
        y.color = z.color;
        y.left = z.left;
        y.right = z.right;
        if (z.left != null) {
          z.left.parent = y;
        }
        if (z.right != null) {
          z.right.parent = y;
        }
        if (z.parent != null) {
          if (z.parent.left == z) {
            z.parent.left = y;
          } else {
            z.parent.right = y;
          }
        } else {
          root = y;
        }
      } else if (y.color == Color.BLACK) {
        removeFixup(x, xParent);
      }
      return z.value;
    }

    V get(K key) {
      Node<K, V> n = findNode(key);
      return (n == null) ? null : n.value;
    }

    void forEach(EntryVisitor<K, V> fn) {
      if (root == null) {
        return;
      }
      Node<K, V> current = treeMinimum(root);
      while (current != null) {
        fn.apply(current.key, current.value);
        current = successor(current);
      }
    }
  }

  private static final class CallSign implements Comparable<CallSign> {
    final int value;

    CallSign(int value) {
      this.value = value;
    }

    @Override
    public int compareTo(CallSign other) {
      if (value == other.value) {
        return 0;
      }
      return (value < other.value) ? -1 : 1;
    }
  }

  private static final class Collision {
    final CallSign aircraftA;
    final CallSign aircraftB;
    final Vector3D position;

    Collision(CallSign a, CallSign b, Vector3D pos) {
      this.aircraftA = a;
      this.aircraftB = b;
      this.position = pos;
    }
  }

  private static final class Motion {
    final CallSign callSign;
    final Vector3D posOne;
    final Vector3D posTwo;

    Motion(CallSign callSign, Vector3D posOne, Vector3D posTwo) {
      this.callSign = callSign;
      this.posOne = posOne;
      this.posTwo = posTwo;
    }

    Vector3D delta() {
      return posTwo.minus(posOne);
    }

    Vector3D findIntersection(Motion other) {
      Vector3D init1 = posOne;
      Vector3D init2 = other.posOne;
      Vector3D vec1 = delta();
      Vector3D vec2 = other.delta();
      double radius = PROXIMITY_RADIUS;

      double a = vec2.minus(vec1).squaredMagnitude();
      if (a != 0.0) {
        double b = 2.0 * init1.minus(init2).dot(vec1.minus(vec2));
        double c = -radius * radius + init2.minus(init1).squaredMagnitude();
        double discr = b * b - 4.0 * a * c;
        if (discr < 0.0) {
          return null;
        }
        double v1 = (-b - Math.sqrt(discr)) / (2.0 * a);
        double v2 = (-b + Math.sqrt(discr)) / (2.0 * a);
        if (v1 <= v2 && ((v1 <= 1.0 && 1.0 <= v2) || (v1 <= 0.0 && 0.0 <= v2)
            || (0.0 <= v1 && v2 <= 1.0))) {
          double v = (v1 <= 0.0) ? 0.0 : v1;
          Vector3D result1 = init1.plus(vec1.times(v));
          Vector3D result2 = init2.plus(vec2.times(v));
          Vector3D result = result1.plus(result2).times(0.5);
          if (result.x >= MIN_X && result.x <= MAX_X && result.y >= MIN_Y
              && result.y <= MAX_Y && result.z >= MIN_Z && result.z <= MAX_Z) {
            return result;
          }
        }
        return null;
      }

      double dist = init2.minus(init1).magnitude();
      if (dist <= radius) {
        return init1.plus(init2).times(0.5);
      }
      return null;
    }
  }

  private static final class Aircraft {
    final CallSign callSign;
    final Vector3D position;

    Aircraft(CallSign callSign, Vector3D position) {
      this.callSign = callSign;
      this.position = position;
    }
  }

  private static boolean isInVoxel(Vector2D voxel, Motion motion) {
    if (voxel.x > MAX_X || voxel.x < MIN_X || voxel.y > MAX_Y || voxel.y < MIN_Y) {
      return false;
    }
    Vector3D init = motion.posOne;
    Vector3D fin = motion.posTwo;
    double vS = GOOD_VOXEL_SIZE;
    double r = PROXIMITY_RADIUS / 2.0;
    double infPos = Double.POSITIVE_INFINITY;
    double infNeg = Double.NEGATIVE_INFINITY;

    double vX = voxel.x;
    double x0 = init.x;
    double xv = fin.x - init.x;

    double vY = voxel.y;
    double y0 = init.y;
    double yv = fin.y - init.y;

    double lowX;
    double highX;
    if (xv == 0.0) {
      lowX = ((vX - r - x0) < 0.0) ? infNeg : infPos;
      highX = ((vX + vS + r - x0) < 0.0) ? infNeg : infPos;
    } else {
      lowX = (vX - r - x0) / xv;
      highX = (vX + vS + r - x0) / xv;
    }
    if (xv < 0.0) {
      double tmp = lowX;
      lowX = highX;
      highX = tmp;
    }

    double lowY;
    double highY;
    if (yv == 0.0) {
      lowY = ((vY - r - y0) < 0.0) ? infNeg : infPos;
      highY = ((vY + vS + r - y0) < 0.0) ? infNeg : infPos;
    } else {
      lowY = (vY - r - y0) / yv;
      highY = (vY + vS + r - y0) / yv;
    }
    if (yv < 0.0) {
      double tmp = lowY;
      lowY = highY;
      highY = tmp;
    }

    boolean xOk = (xv == 0.0 && vX <= x0 + r && x0 - r <= vX + vS)
        || (lowX <= 1.0 && 1.0 <= highX)
        || (lowX <= 0.0 && 0.0 <= highX)
        || (0.0 <= lowX && highX <= 1.0);
    boolean yOk = (yv == 0.0 && vY <= y0 + r && y0 - r <= vY + vS)
        || (lowY <= 1.0 && 1.0 <= highY)
        || (lowY <= 0.0 && 0.0 <= highY)
        || (0.0 <= lowY && highY <= 1.0);
    boolean xyOk = xv == 0.0 || yv == 0.0
        || (lowY <= highX && highX <= highY)
        || (lowY <= lowX && lowX <= highY)
        || (lowX <= lowY && highY <= highX);
    return xOk && yOk && xyOk;
  }

  private static Vector2D voxelHash(Vector3D position) {
    double xDiv = Math.floor(position.x / GOOD_VOXEL_SIZE);
    double yDiv = Math.floor(position.y / GOOD_VOXEL_SIZE);
    double x = GOOD_VOXEL_SIZE * xDiv;
    double y = GOOD_VOXEL_SIZE * yDiv;
    if (position.x < 0.0) {
      x -= GOOD_VOXEL_SIZE;
    }
    if (position.y < 0.0) {
      y -= GOOD_VOXEL_SIZE;
    }
    return new Vector2D(x, y);
  }

  private static void putIntoMap(
      RedBlackTree<Vector2D, List<Motion>> voxelMap,
      Vector2D voxel,
      Motion motion) {
    List<Motion> existing = voxelMap.get(voxel);
    if (existing == null) {
      List<Motion> list = new ArrayList<Motion>();
      list.add(motion);
      voxelMap.put(voxel, list);
    } else {
      existing.add(motion);
    }
  }

  private static void recurse(
      RedBlackTree<Vector2D, List<Motion>> voxelMap,
      RedBlackTree<Vector2D, Boolean> seen,
      Vector2D nextVoxel,
      Motion motion) {
    if (!isInVoxel(nextVoxel, motion)) {
      return;
    }
    Boolean prev = seen.put(nextVoxel, Boolean.TRUE);
    if (prev != null && prev.booleanValue()) {
      return;
    }
    putIntoMap(voxelMap, nextVoxel, motion);
    recurse(voxelMap, seen, nextVoxel.minus(HORIZONTAL), motion);
    recurse(voxelMap, seen, nextVoxel.plus(HORIZONTAL), motion);
    recurse(voxelMap, seen, nextVoxel.minus(VERTICAL), motion);
    recurse(voxelMap, seen, nextVoxel.plus(VERTICAL), motion);
    recurse(voxelMap, seen, nextVoxel.minus(HORIZONTAL).minus(VERTICAL), motion);
    recurse(voxelMap, seen, nextVoxel.minus(HORIZONTAL).plus(VERTICAL), motion);
    recurse(voxelMap, seen, nextVoxel.plus(HORIZONTAL).minus(VERTICAL), motion);
    recurse(voxelMap, seen, nextVoxel.plus(HORIZONTAL).plus(VERTICAL), motion);
  }

  private static List<List<Motion>> reduceCollisionSet(List<Motion> motions) {
    RedBlackTree<Vector2D, List<Motion>> voxelMap = new RedBlackTree<Vector2D, List<Motion>>();
    for (Motion motion : motions) {
      RedBlackTree<Vector2D, Boolean> seen = new RedBlackTree<Vector2D, Boolean>();
      recurse(voxelMap, seen, voxelHash(motion.posOne), motion);
    }
    final List<List<Motion>> result = new ArrayList<List<Motion>>();
    voxelMap.forEach((key, list) -> {
      if (list.size() > 1) {
        result.add(list);
      }
    });
    return result;
  }

  private static final class CollisionDetector {
    private final RedBlackTree<CallSign, Vector3D> state = new RedBlackTree<CallSign, Vector3D>();

    List<Collision> handleNewFrame(List<Aircraft> frame) {
      List<Motion> motions = new ArrayList<Motion>(frame.size());
      final RedBlackTree<CallSign, Boolean> seen = new RedBlackTree<CallSign, Boolean>();

      for (Aircraft aircraft : frame) {
        Vector3D oldPos = state.put(aircraft.callSign, aircraft.position);
        Vector3D newPos = aircraft.position;
        seen.put(aircraft.callSign, Boolean.TRUE);
        motions.add(new Motion(aircraft.callSign, (oldPos != null) ? oldPos : newPos, newPos));
      }

      final List<CallSign> toRemove = new ArrayList<CallSign>();
      state.forEach((key, value) -> {
        Boolean s = seen.get(key);
        if (s == null || !s.booleanValue()) {
          toRemove.add(key);
        }
      });
      for (CallSign key : toRemove) {
        state.remove(key);
      }

      List<List<Motion>> allReduced = reduceCollisionSet(motions);
      List<Collision> collisions = new ArrayList<Collision>();
      for (List<Motion> reduced : allReduced) {
        for (int i = 0; i < reduced.size(); i += 1) {
          Motion m1 = reduced.get(i);
          for (int j = i + 1; j < reduced.size(); j += 1) {
            Motion m2 = reduced.get(j);
            Vector3D hit = m1.findIntersection(m2);
            if (hit != null) {
              collisions.add(new Collision(m1.callSign, m2.callSign, hit));
            }
          }
        }
      }
      return collisions;
    }
  }

  private static final class Simulator {
    private final List<CallSign> aircraft;

    Simulator(int numAircraft) {
      aircraft = new ArrayList<CallSign>(numAircraft);
      for (int i = 0; i < numAircraft; i += 1) {
        aircraft.add(new CallSign(i));
      }
    }

    List<Aircraft> simulate(double time) {
      List<Aircraft> frame = new ArrayList<Aircraft>(aircraft.size());
      for (int i = 0; i < aircraft.size(); i += 2) {
        frame.add(new Aircraft(
            aircraft.get(i),
            new Vector3D(time, Math.cos(time) * 2.0 + i * 3.0, 10.0)));
        frame.add(new Aircraft(
            aircraft.get(i + 1),
            new Vector3D(time, Math.sin(time) * 2.0 + i * 3.0, 10.0)));
      }
      return frame;
    }
  }

  private static int runCd(int numAircraft) {
    int numFrames = 200;
    Simulator simulator = new Simulator(numAircraft);
    CollisionDetector detector = new CollisionDetector();
    int actualCollisions = 0;
    for (int i = 0; i < numFrames; i += 1) {
      double time = i / 10.0;
      actualCollisions += detector.handleNewFrame(simulator.simulate(time)).size();
    }
    return actualCollisions;
  }

  private static boolean verifyCollisions(int actual, int numAircraft) {
    if (numAircraft == 1000 || numAircraft == 500) {
      return actual == 14484;
    }
    if (numAircraft == 250) {
      return actual == 10830;
    }
    if (numAircraft == 200) {
      return actual == 8655;
    }
    if (numAircraft == 100) {
      return actual == 4305;
    }
    if (numAircraft == 10) {
      return actual == 390;
    }
    if (numAircraft == 2) {
      return actual == 42;
    }
    System.err.println(
        "No verification result for " + numAircraft + " found; got " + actual);
    return false;
  }

  @Override
  public boolean innerBenchmarkLoop(int numAircraft) {
    return verifyCollisions(runCd(numAircraft), numAircraft);
  }

  @Override
  public Object benchmark() {
    throw new UnsupportedOperationException("should not be reached");
  }

  @Override
  public boolean verifyResult(Object result) {
    throw new UnsupportedOperationException("should not be reached");
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("CD", new CD(), args, 9, 1, 2, 100);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
