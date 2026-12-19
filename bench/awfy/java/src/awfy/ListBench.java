package awfy;

public final class ListBench extends Harness.Benchmark {
  private static final class Element {
    private int val;
    private Element next;

    Element(int v) {
      val = v;
    }

    int length() {
      if (next == null) {
        return 1;
      }
      return 1 + next.length();
    }

    int getVal() { return val; }
    void setVal(int v) { val = v; }
    Element getNext() { return next; }
    void setNext(Element e) { next = e; }
  }

  @Override
  public Object benchmark() {
    Element x = makeList(15);
    Element y = makeList(10);
    Element z = makeList(6);
    Element result = tail(x, y, z);
    return result.length();
  }

  @Override
  public boolean verifyResult(Object result) {
    return 10 == ((Integer) result).intValue();
  }

  private Element makeList(int length) {
    if (length == 0) {
      return null;
    }
    Element e = new Element(length);
    e.setNext(makeList(length - 1));
    return e;
  }

  private boolean isShorterThan(Element x, Element y) {
    Element xTail = x;
    Element yTail = y;
    while (yTail != null) {
      if (xTail == null) {
        return true;
      }
      xTail = xTail.getNext();
      yTail = yTail.getNext();
    }
    return false;
  }

  private Element tail(Element x, Element y, Element z) {
    if (isShorterThan(y, x)) {
      return tail(
          tail(x.getNext(), y, z),
          tail(y.getNext(), z, x),
          tail(z.getNext(), x, y));
    }
    return z;
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("List", new ListBench(), args, 9, 1, 300, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
