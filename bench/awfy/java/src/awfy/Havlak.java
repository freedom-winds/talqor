package awfy;

import java.util.Arrays;

public final class Havlak extends Harness.Benchmark {
  private static final int INITIAL_VECTOR_SIZE = 10;
  private static final int UNVISITED = 2147483647;
  private static final int MAX_NON_BACK_PREDS = 32 * 1024;

  private interface ForEachInterface<T> {
    void apply(T elem);
  }

  private interface TestInterface<T> {
    boolean test(T elem);
  }

  private static final class SomVector<T> {
    private Object[] storage;
    private int firstIdx;
    private int lastIdx;

    SomVector() {
      this(0);
    }

    SomVector(int size) {
      this.storage = (size > 0) ? new Object[size] : new Object[0];
    }

    @SuppressWarnings("unchecked")
    T at(int idx) {
      if (idx < 0 || idx >= storage.length) {
        return null;
      }
      return (T) storage[idx];
    }

    void atPut(int idx, T val) {
      if (storage.length == 0) {
        storage = new Object[Math.max(idx + 1, INITIAL_VECTOR_SIZE)];
      } else if (idx >= storage.length) {
        int newLen = storage.length;
        while (newLen <= idx) {
          newLen *= 2;
        }
        storage = Arrays.copyOf(storage, newLen);
      }
      storage[idx] = val;
      if (lastIdx < idx + 1) {
        lastIdx = idx + 1;
      }
    }

    void append(T elem) {
      if (storage.length == 0) {
        storage = new Object[INITIAL_VECTOR_SIZE];
      } else if (lastIdx >= storage.length) {
        storage = Arrays.copyOf(storage, storage.length * 2);
      }
      storage[lastIdx] = elem;
      lastIdx += 1;
    }

    boolean isEmpty() {
      return lastIdx == firstIdx;
    }

    int size() {
      return lastIdx - firstIdx;
    }

    @SuppressWarnings("unchecked")
    T removeFirst() {
      if (isEmpty()) {
        return null;
      }
      firstIdx += 1;
      return (T) storage[firstIdx - 1];
    }

    void removeAll() {
      firstIdx = 0;
      lastIdx = 0;
      Arrays.fill(storage, null);
    }

    @SuppressWarnings("unchecked")
    void forEach(ForEachInterface<T> fn) {
      for (int i = firstIdx; i < lastIdx; i += 1) {
        fn.apply((T) storage[i]);
      }
    }

    @SuppressWarnings("unchecked")
    boolean hasSome(TestInterface<T> pred) {
      for (int i = firstIdx; i < lastIdx; i += 1) {
        if (pred.test((T) storage[i])) {
          return true;
        }
      }
      return false;
    }
  }

  private static final class SomIntSet {
    private final SomVector<Integer> items;

    SomIntSet() {
      this(INITIAL_VECTOR_SIZE);
    }

    SomIntSet(int size) {
      items = new SomVector<Integer>(size);
    }

    int size() {
      return items.size();
    }

    boolean contains(final int val) {
      return items.hasSome(it -> it.intValue() == val);
    }

    void add(int val) {
      if (!contains(val)) {
        items.append(Integer.valueOf(val));
      }
    }

    void forEach(ForEachInterface<Integer> fn) {
      items.forEach(fn);
    }
  }

  private static final class SomIdentitySet<T> {
    private final SomVector<T> items;

    SomIdentitySet() {
      this(INITIAL_VECTOR_SIZE);
    }

    SomIdentitySet(int size) {
      items = new SomVector<T>(size);
    }

    boolean contains(final T obj) {
      return items.hasSome(it -> it == obj);
    }

    void add(T obj) {
      if (!contains(obj)) {
        items.append(obj);
      }
    }

    void forEach(ForEachInterface<T> fn) {
      items.forEach(fn);
    }
  }

  private static final class SomIdentityDict {
    private static final class Entry {
      final int hash;
      final BasicBlock key;
      int value;
      Entry next;

      Entry(int hash, BasicBlock key, int value, Entry next) {
        this.hash = hash;
        this.key = key;
        this.value = value;
        this.next = next;
      }
    }

    private Entry[] buckets;
    private int size;

    SomIdentityDict() {
      this(16);
    }

    SomIdentityDict(int capacity) {
      this.buckets = new Entry[capacity];
    }

    private static int computeHash(BasicBlock key) {
      if (key == null) {
        return 0;
      }
      int h = key.customHash();
      return h ^ (h >>> 16);
    }

    private int bucketIdx(int hash) {
      return (buckets.length - 1) & hash;
    }

    private void resize() {
      int oldLen = buckets.length;
      Entry[] oldBuckets = buckets;
      buckets = new Entry[oldLen * 2];
      int newMask = buckets.length - 1;
      for (int i = 0; i < oldLen; i += 1) {
        Entry current = oldBuckets[i];
        if (current == null) {
          continue;
        }
        if (current.next == null) {
          buckets[current.hash & newMask] = current;
        } else {
          Entry loHead = null;
          Entry loTail = null;
          Entry hiHead = null;
          Entry hiTail = null;
          while (current != null) {
            if ((current.hash & oldLen) == 0) {
              if (loTail == null) {
                loHead = current;
              } else {
                loTail.next = current;
              }
              loTail = current;
            } else {
              if (hiTail == null) {
                hiHead = current;
              } else {
                hiTail.next = current;
              }
              hiTail = current;
            }
            current = current.next;
          }
          if (loTail != null) {
            loTail.next = null;
            buckets[i] = loHead;
          }
          if (hiTail != null) {
            hiTail.next = null;
            buckets[i + oldLen] = hiHead;
          }
        }
      }
    }

    int at(BasicBlock key) {
      int hash = computeHash(key);
      Entry e = buckets[bucketIdx(hash)];
      while (e != null) {
        if (e.hash == hash && e.key == key) {
          return e.value;
        }
        e = e.next;
      }
      return 0;
    }

    void atPut(BasicBlock key, int value) {
      int hash = computeHash(key);
      int idx = bucketIdx(hash);
      Entry current = buckets[idx];
      if (current == null) {
        buckets[idx] = new Entry(hash, key, value, null);
        size += 1;
      } else {
        while (true) {
          if (current.hash == hash && current.key == key) {
            current.value = value;
            return;
          }
          if (current.next == null) {
            size += 1;
            current.next = new Entry(hash, key, value, null);
            break;
          }
          current = current.next;
        }
      }
      if (size > buckets.length) {
        resize();
      }
    }

    void removeAll() {
      Arrays.fill(buckets, null);
      size = 0;
    }
  }

  private enum BasicBlockClass {
    TOP,
    NON_HEADER,
    REDUCIBLE,
    SELF,
    IRREDUCIBLE,
    DEAD,
    LAST
  }

  private static final class BasicBlock {
    final int name;
    final SomVector<BasicBlock> inEdges;
    final SomVector<BasicBlock> outEdges;

    BasicBlock(int bbName) {
      this.name = bbName;
      this.inEdges = new SomVector<BasicBlock>(2);
      this.outEdges = new SomVector<BasicBlock>(2);
    }

    int getNumPred() {
      return inEdges.size();
    }

    void addOutEdge(BasicBlock to) {
      outEdges.append(to);
    }

    void addInEdge(BasicBlock from) {
      inEdges.append(from);
    }

    int customHash() {
      return name;
    }
  }

  private static final class BasicBlockEdge {
    final BasicBlock from;
    final BasicBlock to;

    BasicBlockEdge(BasicBlock f, BasicBlock t) {
      this.from = f;
      this.to = t;
      from.addOutEdge(to);
      to.addInEdge(from);
    }
  }

  private static final class ControlFlowGraph {
    BasicBlock startBasicBlock;
    final SomVector<BasicBlock> basicBlocks = new SomVector<BasicBlock>();
    final SomVector<BasicBlockEdge> edgeList = new SomVector<BasicBlockEdge>();

    BasicBlock createNode(int name) {
      BasicBlock node = basicBlocks.at(name);
      if (node == null) {
        node = new BasicBlock(name);
        basicBlocks.atPut(name, node);
      }
      if (numNodes() == 1) {
        startBasicBlock = node;
      }
      return node;
    }

    void addEdge(int fromName, int toName) {
      BasicBlock from = createNode(fromName);
      BasicBlock to = createNode(toName);
      edgeList.append(new BasicBlockEdge(from, to));
    }

    int numNodes() {
      return basicBlocks.size();
    }
  }

  private static final class SimpleLoop {
    final boolean isReducible;
    SimpleLoop parent;
    boolean isRoot;
    int nestingLevel;
    int depthLevel;
    int counter;
    final SomIdentitySet<BasicBlock> basicBlocks = new SomIdentitySet<BasicBlock>();
    final SomIdentitySet<SimpleLoop> children = new SomIdentitySet<SimpleLoop>();
    final BasicBlock header;

    SimpleLoop(BasicBlock bb, boolean reducible) {
      this.isReducible = reducible;
      this.header = bb;
      if (bb != null) {
        basicBlocks.add(bb);
      }
    }

    void addNode(BasicBlock bb) {
      basicBlocks.add(bb);
    }

    void addChildLoop(SimpleLoop loop) {
      children.add(loop);
    }

    void setParent(SimpleLoop p) {
      parent = p;
      parent.addChildLoop(this);
    }

    void setNestingLevel(int level) {
      nestingLevel = level;
      if (level == 0) {
        isRoot = true;
      }
    }
  }

  private static final class LoopStructureGraph {
    private int loopCounter;
    private final SomVector<SimpleLoop> loops = new SomVector<SimpleLoop>();
    private final SimpleLoop root;

    LoopStructureGraph() {
      root = new SimpleLoop(null, true);
      root.setNestingLevel(0);
      root.counter = loopCounter;
      loopCounter += 1;
      loops.append(root);
    }

    private void calculateNestingLevelRec(final SimpleLoop loop, final int depth) {
      loop.depthLevel = depth;
      loop.children.forEach(child -> {
        calculateNestingLevelRec(child, depth + 1);
        loop.setNestingLevel(Math.max(loop.nestingLevel, 1 + child.nestingLevel));
      });
    }

    SimpleLoop createNewLoop(BasicBlock bb, boolean isReducible) {
      SimpleLoop loop = new SimpleLoop(bb, isReducible);
      loop.counter = loopCounter;
      loopCounter += 1;
      loops.append(loop);
      return loop;
    }

    void calculateNestingLevel() {
      loops.forEach(loop -> {
        if (!loop.isRoot && loop.parent == null) {
          loop.setParent(root);
        }
      });
      calculateNestingLevelRec(root, 0);
    }

    int numLoops() {
      return loops.size();
    }
  }

  private static final class UnionFindNode {
    UnionFindNode parent;
    BasicBlock bb;
    int dfsNumber;
    SimpleLoop loop;

    void initNode(BasicBlock block, int dfsNum) {
      parent = this;
      bb = block;
      dfsNumber = dfsNum;
      loop = null;
    }

    UnionFindNode findSet() {
      SomVector<UnionFindNode> nodeList = new SomVector<UnionFindNode>();
      UnionFindNode node = this;
      while (node != node.parent) {
        if (node.parent != node.parent.parent) {
          nodeList.append(node);
        }
        node = node.parent;
      }
      final UnionFindNode rootNode = node;
      nodeList.forEach(item -> item.unionWith(rootNode));
      return node;
    }

    void unionWith(UnionFindNode other) {
      parent = other;
    }
  }

  private static final class HavlakLoopFinder {
    private final ControlFlowGraph cfg;
    private final LoopStructureGraph lsg;
    private final SomVector<SomIntSet> nonBackPreds = new SomVector<SomIntSet>();
    private final SomVector<SomVector<Integer>> backPreds = new SomVector<SomVector<Integer>>();
    private final SomIdentityDict number = new SomIdentityDict();
    private int maxSize;
    private int[] header;
    private BasicBlockClass[] type;
    private int[] last;
    private UnionFindNode[] nodes;

    HavlakLoopFinder(ControlFlowGraph cfg, LoopStructureGraph lsg) {
      this.cfg = cfg;
      this.lsg = lsg;
    }

    private boolean isAncestor(int w, int v) {
      return w <= v && v <= last[w];
    }

    private int doDfs(BasicBlock currentNode, int current) {
      nodes[current].initNode(currentNode, current);
      number.atPut(currentNode, current);
      final int[] lastId = new int[] { current };
      currentNode.outEdges.forEach(target -> {
        if (number.at(target) == UNVISITED) {
          lastId[0] = doDfs(target, lastId[0] + 1);
        }
      });
      last[current] = lastId[0];
      return lastId[0];
    }

    private void initAllNodes() {
      cfg.basicBlocks.forEach(bb -> number.atPut(bb, UNVISITED));
      doDfs(cfg.startBasicBlock, 0);
    }

    private void processEdges(BasicBlock nodeW, final int w) {
      if (nodeW.getNumPred() <= 0) {
        return;
      }
      nodeW.inEdges.forEach(nodeV -> {
        int v = number.at(nodeV);
        if (v != UNVISITED) {
          if (isAncestor(w, v)) {
            backPreds.at(w).append(Integer.valueOf(v));
          } else {
            nonBackPreds.at(w).add(v);
          }
        }
      });
    }

    private void identifyEdges(int size) {
      for (int w = 0; w < size; w += 1) {
        header[w] = 0;
        type[w] = BasicBlockClass.NON_HEADER;
        BasicBlock nodeW = nodes[w].bb;
        if (nodeW == null) {
          type[w] = BasicBlockClass.DEAD;
        } else {
          processEdges(nodeW, w);
        }
      }
    }

    private void stepD(final int w, final SomVector<UnionFindNode> nodePool) {
      backPreds.at(w).forEach(vObj -> {
        int v = vObj.intValue();
        if (v != w) {
          nodePool.append(nodes[v].findSet());
        } else {
          type[w] = BasicBlockClass.SELF;
        }
      });
    }

    private void stepEProcessNonBackPreds(
        final int w,
        final SomVector<UnionFindNode> nodePool,
        final SomVector<UnionFindNode> workList,
        UnionFindNode x) {
      nonBackPreds.at(x.dfsNumber).forEach(iObj -> {
        UnionFindNode y = nodes[iObj.intValue()];
        final UnionFindNode ydash = y.findSet();
        if (!isAncestor(w, ydash.dfsNumber)) {
          type[w] = BasicBlockClass.IRREDUCIBLE;
          nonBackPreds.at(w).add(ydash.dfsNumber);
        } else if (ydash.dfsNumber != w) {
          if (!nodePool.hasSome(e -> e == ydash)) {
            workList.append(ydash);
            nodePool.append(ydash);
          }
        }
      });
    }

    private void setLoopAttributes(
        final int w,
        SomVector<UnionFindNode> nodePool,
        final SimpleLoop loop) {
      nodes[w].loop = loop;
      nodePool.forEach(node -> {
        header[node.dfsNumber] = w;
        node.unionWith(nodes[w]);
        if (node.loop != null) {
          node.loop.setParent(loop);
        } else {
          loop.addNode(node.bb);
        }
      });
    }

    void findLoops() {
      if (cfg.startBasicBlock == null) {
        return;
      }
      int size = cfg.numNodes();
      nonBackPreds.removeAll();
      backPreds.removeAll();
      number.removeAll();

      if (size > maxSize) {
        header = new int[size];
        type = new BasicBlockClass[size];
        Arrays.fill(type, BasicBlockClass.TOP);
        last = new int[size];
        nodes = new UnionFindNode[size];
        maxSize = size;
      }

      for (int i = 0; i < size; i += 1) {
        nonBackPreds.append(new SomIntSet());
        backPreds.append(new SomVector<Integer>());
        nodes[i] = new UnionFindNode();
      }

      initAllNodes();
      identifyEdges(size);
      header[0] = 0;

      for (int w = size - 1; w >= 0; w -= 1) {
        SomVector<UnionFindNode> nodePool = new SomVector<UnionFindNode>();
        BasicBlock nodeW = nodes[w].bb;
        if (nodeW != null) {
          stepD(w, nodePool);
          final SomVector<UnionFindNode> workList = new SomVector<UnionFindNode>();
          nodePool.forEach(n -> workList.append(n));
          if (nodePool.size() != 0) {
            type[w] = BasicBlockClass.REDUCIBLE;
          }
          while (!workList.isEmpty()) {
            UnionFindNode x = workList.removeFirst();
            if (nonBackPreds.at(x.dfsNumber).size() > MAX_NON_BACK_PREDS) {
              return;
            }
            stepEProcessNonBackPreds(w, nodePool, workList, x);
          }
        }
        if (nodePool.size() > 0 || type[w] == BasicBlockClass.SELF) {
          SimpleLoop loop = lsg.createNewLoop(nodeW, type[w] != BasicBlockClass.IRREDUCIBLE);
          setLoopAttributes(w, nodePool, loop);
        }
      }
    }
  }

  private static final class LoopResult {
    final int numLoops;
    final int numNodes;

    LoopResult(int numLoops, int numNodes) {
      this.numLoops = numLoops;
      this.numNodes = numNodes;
    }
  }

  private static final class LoopTesterApp {
    private final ControlFlowGraph cfg = new ControlFlowGraph();
    private final LoopStructureGraph lsg = new LoopStructureGraph();

    LoopTesterApp() {
      cfg.createNode(0);
    }

    private int buildDiamond(int start) {
      cfg.addEdge(start, start + 1);
      cfg.addEdge(start, start + 2);
      cfg.addEdge(start + 1, start + 3);
      cfg.addEdge(start + 2, start + 3);
      return start + 3;
    }

    private void buildConnect(int start, int end) {
      cfg.addEdge(start, end);
    }

    private int buildStraight(int start, int n) {
      for (int i = 0; i < n; i += 1) {
        buildConnect(start + i, start + i + 1);
      }
      return start + n;
    }

    private int buildBaseLoop(int from) {
      int header = buildStraight(from, 1);
      int diamond1 = buildDiamond(header);
      int d11 = buildStraight(diamond1, 1);
      int diamond2 = buildDiamond(d11);
      int footer = buildStraight(diamond2, 1);
      buildConnect(diamond2, d11);
      buildConnect(diamond1, header);
      buildConnect(footer, from);
      footer = buildStraight(footer, 1);
      return footer;
    }

    private void constructSimpleCfg() {
      cfg.createNode(0);
      buildBaseLoop(0);
      cfg.createNode(1);
      cfg.addEdge(0, 2);
    }

    private void constructCfg(int parLoops, int pparLoops, int ppparLoops) {
      int n = 2;
      for (int p = 0; p < parLoops; p += 1) {
        cfg.createNode(n + 1);
        buildConnect(2, n + 1);
        n += 1;
        for (int pp = 0; pp < pparLoops; pp += 1) {
          int top = n;
          n = buildStraight(n, 1);
          for (int ppp = 0; ppp < ppparLoops; ppp += 1) {
            n = buildBaseLoop(n);
          }
          int bottom = buildStraight(n, 1);
          buildConnect(n, top);
          n = bottom;
        }
        buildConnect(n, 1);
      }
    }

    private void findLoops(LoopStructureGraph loopStructure) {
      HavlakLoopFinder finder = new HavlakLoopFinder(cfg, loopStructure);
      finder.findLoops();
    }

    private void addDummyLoops(int numDummyLoops) {
      for (int i = 0; i < numDummyLoops; i += 1) {
        findLoops(lsg);
      }
    }

    LoopResult run(
        int numDummyLoops,
        int findLoopIterations,
        int parLoops,
        int pparLoops,
        int ppparLoops) {
      constructSimpleCfg();
      addDummyLoops(numDummyLoops);
      constructCfg(parLoops, pparLoops, ppparLoops);
      findLoops(lsg);
      for (int i = 0; i < findLoopIterations; i += 1) {
        LoopStructureGraph scratch = new LoopStructureGraph();
        findLoops(scratch);
      }
      lsg.calculateNestingLevel();
      return new LoopResult(lsg.numLoops(), cfg.numNodes());
    }
  }

  private static boolean verifyCounts(LoopResult res, int innerIterations) {
    if (innerIterations == 15000) {
      return res.numLoops == 46602 && res.numNodes == 5213;
    }
    if (innerIterations == 1500) {
      return res.numLoops == 6102 && res.numNodes == 5213;
    }
    if (innerIterations == 150) {
      return res.numLoops == 2052 && res.numNodes == 5213;
    }
    if (innerIterations == 15) {
      return res.numLoops == 1647 && res.numNodes == 5213;
    }
    if (innerIterations == 1) {
      return res.numLoops == 1605 && res.numNodes == 5213;
    }
    System.err.println(
        "No verification result for " + innerIterations + " found; got "
            + res.numLoops + ", " + res.numNodes);
    return false;
  }

  @Override
  public boolean innerBenchmarkLoop(int innerIterations) {
    LoopTesterApp app = new LoopTesterApp();
    LoopResult res = app.run(innerIterations, 50, 10, 10, 5);
    return verifyCounts(res, innerIterations);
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
    int rc = Harness.run("Havlak", new Havlak(), args, 9, 1, 5, 1);
    if (rc != 0) {
      System.exit(rc);
    }
  }
}
