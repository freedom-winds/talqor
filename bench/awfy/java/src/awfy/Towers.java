package awfy;

public final class Towers extends Harness.Benchmark {
  private static final class TowersDisk {
    private final int size;
    private TowersDisk next;

    TowersDisk(int size) {
      this.size = size;
    }

    int getSize() { return size; }
    TowersDisk getNext() { return next; }
    void setNext(TowersDisk disk) { next = disk; }
  }

  private TowersDisk[] piles;
  private int movesDone;

  @Override
  public Object benchmark() {
    piles = new TowersDisk[3];
    buildTowerAt(0, 13);
    movesDone = 0;
    moveDisks(13, 0, 1);
    return movesDone;
  }

  @Override
  public boolean verifyResult(Object result) {
    return 8191 == ((Integer) result).intValue();
  }

  private void pushDisk(TowersDisk disk, int pile) {
    TowersDisk top = piles[pile];
    if (top != null && disk.getSize() >= top.getSize()) {
      System.err.println("Cannot put a big disk on a smaller one");
      System.exit(1);
    }
    disk.setNext(top);
    piles[pile] = disk;
  }

  private TowersDisk popDiskFrom(int pile) {
    TowersDisk top = piles[pile];
    if (top == null) {
      System.err.println("Attempting to remove a disk from an empty pile");
      System.exit(1);
    }
    piles[pile] = top.getNext();
    top.setNext(null);
    return top;
  }

  private void moveTopDisk(int fromPile, int toPile) {
    pushDisk(popDiskFrom(fromPile), toPile);
    movesDone += 1;
  }

  private void buildTowerAt(int pile, int disks) {
    for (int i = disks; i >= 0; i -= 1) {
      pushDisk(new TowersDisk(i), pile);
    }
  }

  private void moveDisks(int disks, int fromPile, int toPile) {
    if (disks == 1) {
      moveTopDisk(fromPile, toPile);
    } else {
      int otherPile = (3 - fromPile) - toPile;
      moveDisks(disks - 1, fromPile, otherPile);
      moveTopDisk(fromPile, toPile);
      moveDisks(disks - 1, otherPile, toPile);
    }
  }

  // === AWFY HARNESS ===
  public static void main(String[] args) {
    int rc = Harness.run("Towers", new Towers(), args, 9, 1, 50, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
