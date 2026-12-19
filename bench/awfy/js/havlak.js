'use strict';

const { Benchmark, runBenchmark } = require('./harness');

const INITIAL_VECTOR_SIZE = 10;
const UNVISITED = 2147483647;
const MAX_NON_BACK_PREDS = 32 * 1024;

class SomVector {
  constructor(size = 0) {
    this.storage = size > 0 ? new Array(size).fill(null) : [];
    this.firstIdx = 0;
    this.lastIdx = 0;
  }

  at(idx) {
    if (idx < 0 || idx >= this.storage.length) return null;
    return this.storage[idx];
  }

  atPut(idx, val) {
    if (this.storage.length === 0) {
      this.storage = new Array(Math.max(idx + 1, INITIAL_VECTOR_SIZE)).fill(null);
    } else if (idx >= this.storage.length) {
      let newLen = this.storage.length;
      while (newLen <= idx) newLen *= 2;
      while (this.storage.length < newLen) this.storage.push(null);
    }
    this.storage[idx] = val;
    if (this.lastIdx < idx + 1) this.lastIdx = idx + 1;
  }

  append(elem) {
    if (this.storage.length === 0) {
      this.storage = new Array(INITIAL_VECTOR_SIZE).fill(null);
    } else if (this.lastIdx >= this.storage.length) {
      const target = this.storage.length * 2;
      while (this.storage.length < target) this.storage.push(null);
    }
    this.storage[this.lastIdx] = elem;
    this.lastIdx += 1;
  }

  isEmpty() { return this.lastIdx === this.firstIdx; }
  size() { return this.lastIdx - this.firstIdx; }

  removeFirst() {
    if (this.isEmpty()) return null;
    this.firstIdx += 1;
    return this.storage[this.firstIdx - 1];
  }

  removeAll() {
    this.firstIdx = 0;
    this.lastIdx = 0;
    this.storage.fill(null);
  }

  forEach(fn) {
    for (let i = this.firstIdx; i < this.lastIdx; i += 1) {
      fn(this.storage[i]);
    }
  }

  hasSome(pred) {
    for (let i = this.firstIdx; i < this.lastIdx; i += 1) {
      if (pred(this.storage[i])) return true;
    }
    return false;
  }
}

class SomIntSet {
  constructor(size = INITIAL_VECTOR_SIZE) { this.items = new SomVector(size); }
  size() { return this.items.size(); }
  contains(val) { return this.items.hasSome((it) => it === val); }
  add(val) { if (!this.contains(val)) this.items.append(val); }
  forEach(fn) { this.items.forEach(fn); }
}

class SomIdentitySet {
  constructor(size = INITIAL_VECTOR_SIZE) { this.items = new SomVector(size); }
  contains(obj) { return this.items.hasSome((it) => it === obj); }
  add(obj) { if (!this.contains(obj)) this.items.append(obj); }
  forEach(fn) { this.items.forEach(fn); }
}

class DictEntry {
  constructor(hash, key, value, next) {
    this.hash = hash;
    this.key = key;
    this.value = value;
    this.next = next;
  }
}

class SomIdentityDict {
  constructor(capacity = 16) {
    this.buckets = new Array(capacity).fill(null);
    this.size = 0;
  }

  static computeHash(key) {
    if (key === null) return 0;
    const h = key.customHash() >>> 0;
    return (h ^ (h >>> 16)) | 0;
  }

  bucketIdx(hash) {
    return (this.buckets.length - 1) & hash;
  }

  resize() {
    const oldLen = this.buckets.length;
    const oldBuckets = this.buckets;
    this.buckets = new Array(oldLen * 2).fill(null);
    const newMask = this.buckets.length - 1;
    for (let i = 0; i < oldLen; i += 1) {
      let current = oldBuckets[i];
      if (current === null) continue;
      if (current.next === null) {
        this.buckets[current.hash & newMask] = current;
      } else {
        let loHead = null; let loTail = null;
        let hiHead = null; let hiTail = null;
        while (current !== null) {
          if ((current.hash & oldLen) === 0) {
            if (loTail === null) loHead = current; else loTail.next = current;
            loTail = current;
          } else {
            if (hiTail === null) hiHead = current; else hiTail.next = current;
            hiTail = current;
          }
          current = current.next;
        }
        if (loTail !== null) { loTail.next = null; this.buckets[i] = loHead; }
        if (hiTail !== null) { hiTail.next = null; this.buckets[i + oldLen] = hiHead; }
      }
    }
  }

  at(key) {
    const hash = SomIdentityDict.computeHash(key);
    let e = this.buckets[this.bucketIdx(hash)];
    while (e !== null) {
      if (e.hash === hash && e.key === key) return e.value;
      e = e.next;
    }
    return 0;
  }

  atPut(key, value) {
    const hash = SomIdentityDict.computeHash(key);
    const idx = this.bucketIdx(hash);
    let current = this.buckets[idx];
    if (current === null) {
      this.buckets[idx] = new DictEntry(hash, key, value, null);
      this.size += 1;
    } else {
      while (true) {
        if (current.hash === hash && current.key === key) {
          current.value = value;
          return;
        }
        if (current.next === null) {
          this.size += 1;
          current.next = new DictEntry(hash, key, value, null);
          break;
        }
        current = current.next;
      }
    }
    if (this.size > this.buckets.length) this.resize();
  }

  removeAll() {
    this.buckets.fill(null);
    this.size = 0;
  }
}

const BB_TOP = 0;
const BB_NON_HEADER = 1;
const BB_REDUCIBLE = 2;
const BB_SELF = 3;
const BB_IRREDUCIBLE = 4;
const BB_DEAD = 5;

class BasicBlock {
  constructor(name) {
    this.name = name;
    this.inEdges = new SomVector(2);
    this.outEdges = new SomVector(2);
  }
  getNumPred() { return this.inEdges.size(); }
  addOutEdge(to) { this.outEdges.append(to); }
  addInEdge(from) { this.inEdges.append(from); }
  customHash() { return this.name; }
}

class BasicBlockEdge {
  constructor(from, to) {
    this.from = from;
    this.to = to;
    from.addOutEdge(to);
    to.addInEdge(from);
  }
}

class ControlFlowGraph {
  constructor() {
    this.startBasicBlock = null;
    this.basicBlocks = new SomVector();
    this.edgeList = new SomVector();
  }

  createNode(name) {
    let node = this.basicBlocks.at(name);
    if (node === null) {
      node = new BasicBlock(name);
      this.basicBlocks.atPut(name, node);
    }
    if (this.numNodes() === 1) this.startBasicBlock = node;
    return node;
  }

  addEdge(fromName, toName) {
    const from = this.createNode(fromName);
    const to = this.createNode(toName);
    this.edgeList.append(new BasicBlockEdge(from, to));
  }

  numNodes() { return this.basicBlocks.size(); }
}

class SimpleLoop {
  constructor(bb, reducible) {
    this.isReducible = reducible;
    this.parent = null;
    this.isRoot = false;
    this.nestingLevel = 0;
    this.depthLevel = 0;
    this.counter = 0;
    this.basicBlocks = new SomIdentitySet();
    this.children = new SomIdentitySet();
    this.header = bb;
    if (bb !== null) this.basicBlocks.add(bb);
  }

  addNode(bb) { this.basicBlocks.add(bb); }
  addChildLoop(loop) { this.children.add(loop); }
  setParent(p) { this.parent = p; p.addChildLoop(this); }
  setNestingLevel(level) {
    this.nestingLevel = level;
    if (level === 0) this.isRoot = true;
  }
}

class LoopStructureGraph {
  constructor() {
    this.loopCounter = 0;
    this.loops = new SomVector();
    this.root = new SimpleLoop(null, true);
    this.root.setNestingLevel(0);
    this.root.counter = this.loopCounter;
    this.loopCounter += 1;
    this.loops.append(this.root);
  }

  createNewLoop(bb, isReducible) {
    const loop = new SimpleLoop(bb, isReducible);
    loop.counter = this.loopCounter;
    this.loopCounter += 1;
    this.loops.append(loop);
    return loop;
  }

  calculateNestingLevelRec(loop, depth) {
    loop.depthLevel = depth;
    loop.children.forEach((child) => {
      this.calculateNestingLevelRec(child, depth + 1);
      loop.setNestingLevel(Math.max(loop.nestingLevel, 1 + child.nestingLevel));
    });
  }

  calculateNestingLevel() {
    this.loops.forEach((loop) => {
      if (!loop.isRoot && loop.parent === null) loop.setParent(this.root);
    });
    this.calculateNestingLevelRec(this.root, 0);
  }

  numLoops() { return this.loops.size(); }
}

class UnionFindNode {
  constructor() {
    this.parent = null;
    this.bb = null;
    this.dfsNumber = 0;
    this.loop = null;
  }

  initNode(block, dfsNum) {
    this.parent = this;
    this.bb = block;
    this.dfsNumber = dfsNum;
    this.loop = null;
  }

  findSet() {
    const nodeList = new SomVector();
    let node = this;
    while (node !== node.parent) {
      if (node.parent !== node.parent.parent) nodeList.append(node);
      node = node.parent;
    }
    nodeList.forEach((item) => item.unionWith(node));
    return node;
  }

  unionWith(other) { this.parent = other; }
}

class HavlakLoopFinder {
  constructor(cfg, lsg) {
    this.cfg = cfg;
    this.lsg = lsg;
    this.nonBackPreds = new SomVector();
    this.backPreds = new SomVector();
    this.number = new SomIdentityDict();
    this.maxSize = 0;
    this.header = [];
    this.type = [];
    this.last = [];
    this.nodes = [];
  }

  isAncestor(w, v) { return w <= v && v <= this.last[w]; }

  doDfs(currentNode, current) {
    this.nodes[current].initNode(currentNode, current);
    this.number.atPut(currentNode, current);
    let lastId = current;
    currentNode.outEdges.forEach((target) => {
      if (this.number.at(target) === UNVISITED) {
        lastId = this.doDfs(target, lastId + 1);
      }
    });
    this.last[current] = lastId;
    return lastId;
  }

  initAllNodes() {
    this.cfg.basicBlocks.forEach((bb) => this.number.atPut(bb, UNVISITED));
    this.doDfs(this.cfg.startBasicBlock, 0);
  }

  processEdges(nodeW, w) {
    if (nodeW.getNumPred() <= 0) return;
    nodeW.inEdges.forEach((nodeV) => {
      const v = this.number.at(nodeV);
      if (v !== UNVISITED) {
        if (this.isAncestor(w, v)) {
          this.backPreds.at(w).append(v);
        } else {
          this.nonBackPreds.at(w).add(v);
        }
      }
    });
  }

  identifyEdges(size) {
    for (let w = 0; w < size; w += 1) {
      this.header[w] = 0;
      this.type[w] = BB_NON_HEADER;
      const nodeW = this.nodes[w].bb;
      if (nodeW === null) {
        this.type[w] = BB_DEAD;
      } else {
        this.processEdges(nodeW, w);
      }
    }
  }

  stepD(w, nodePool) {
    this.backPreds.at(w).forEach((v) => {
      if (v !== w) {
        nodePool.append(this.nodes[v].findSet());
      } else {
        this.type[w] = BB_SELF;
      }
    });
  }

  stepEProcessNonBackPreds(w, nodePool, workList, x) {
    this.nonBackPreds.at(x.dfsNumber).forEach((i) => {
      const y = this.nodes[i];
      const ydash = y.findSet();
      if (!this.isAncestor(w, ydash.dfsNumber)) {
        this.type[w] = BB_IRREDUCIBLE;
        this.nonBackPreds.at(w).add(ydash.dfsNumber);
      } else if (ydash.dfsNumber !== w) {
        if (!nodePool.hasSome((e) => e === ydash)) {
          workList.append(ydash);
          nodePool.append(ydash);
        }
      }
    });
  }

  setLoopAttributes(w, nodePool, loop) {
    this.nodes[w].loop = loop;
    nodePool.forEach((node) => {
      this.header[node.dfsNumber] = w;
      node.unionWith(this.nodes[w]);
      if (node.loop !== null) {
        node.loop.setParent(loop);
      } else {
        loop.addNode(node.bb);
      }
    });
  }

  findLoops() {
    if (this.cfg.startBasicBlock === null) return;
    const size = this.cfg.numNodes();
    this.nonBackPreds.removeAll();
    this.backPreds.removeAll();
    this.number.removeAll();

    if (size > this.maxSize) {
      this.header = new Array(size).fill(0);
      this.type = new Array(size).fill(BB_TOP);
      this.last = new Array(size).fill(0);
      this.nodes = new Array(size).fill(null);
      this.maxSize = size;
    }

    for (let i = 0; i < size; i += 1) {
      this.nonBackPreds.append(new SomIntSet());
      this.backPreds.append(new SomVector());
      this.nodes[i] = new UnionFindNode();
    }

    this.initAllNodes();
    this.identifyEdges(size);
    this.header[0] = 0;

    for (let w = size - 1; w >= 0; w -= 1) {
      const nodePool = new SomVector();
      const nodeW = this.nodes[w].bb;
      if (nodeW !== null) {
        this.stepD(w, nodePool);
        const workList = new SomVector();
        nodePool.forEach((n) => workList.append(n));
        if (nodePool.size() !== 0) this.type[w] = BB_REDUCIBLE;
        while (!workList.isEmpty()) {
          const x = workList.removeFirst();
          if (this.nonBackPreds.at(x.dfsNumber).size() > MAX_NON_BACK_PREDS) return;
          this.stepEProcessNonBackPreds(w, nodePool, workList, x);
        }
      }
      if (nodePool.size() > 0 || this.type[w] === BB_SELF) {
        const loop = this.lsg.createNewLoop(nodeW, this.type[w] !== BB_IRREDUCIBLE);
        this.setLoopAttributes(w, nodePool, loop);
      }
    }
  }
}

class LoopTesterApp {
  constructor() {
    this.cfg = new ControlFlowGraph();
    this.lsg = new LoopStructureGraph();
    this.cfg.createNode(0);
  }

  buildDiamond(start) {
    this.cfg.addEdge(start, start + 1);
    this.cfg.addEdge(start, start + 2);
    this.cfg.addEdge(start + 1, start + 3);
    this.cfg.addEdge(start + 2, start + 3);
    return start + 3;
  }

  buildConnect(start, end) { this.cfg.addEdge(start, end); }

  buildStraight(start, n) {
    for (let i = 0; i < n; i += 1) this.buildConnect(start + i, start + i + 1);
    return start + n;
  }

  buildBaseLoop(from) {
    const header = this.buildStraight(from, 1);
    const diamond1 = this.buildDiamond(header);
    const d11 = this.buildStraight(diamond1, 1);
    const diamond2 = this.buildDiamond(d11);
    let footer = this.buildStraight(diamond2, 1);
    this.buildConnect(diamond2, d11);
    this.buildConnect(diamond1, header);
    this.buildConnect(footer, from);
    footer = this.buildStraight(footer, 1);
    return footer;
  }

  constructSimpleCfg() {
    this.cfg.createNode(0);
    this.buildBaseLoop(0);
    this.cfg.createNode(1);
    this.cfg.addEdge(0, 2);
  }

  constructCfg(parLoops, pparLoops, ppparLoops) {
    let n = 2;
    for (let p = 0; p < parLoops; p += 1) {
      this.cfg.createNode(n + 1);
      this.buildConnect(2, n + 1);
      n += 1;
      for (let pp = 0; pp < pparLoops; pp += 1) {
        const top = n;
        n = this.buildStraight(n, 1);
        for (let ppp = 0; ppp < ppparLoops; ppp += 1) n = this.buildBaseLoop(n);
        const bottom = this.buildStraight(n, 1);
        this.buildConnect(n, top);
        n = bottom;
      }
      this.buildConnect(n, 1);
    }
  }

  findLoops(lsg) {
    new HavlakLoopFinder(this.cfg, lsg).findLoops();
  }

  addDummyLoops(numDummyLoops) {
    for (let i = 0; i < numDummyLoops; i += 1) this.findLoops(this.lsg);
  }

  run(numDummyLoops, findLoopIterations, parLoops, pparLoops, ppparLoops) {
    this.constructSimpleCfg();
    this.addDummyLoops(numDummyLoops);
    this.constructCfg(parLoops, pparLoops, ppparLoops);
    this.findLoops(this.lsg);
    for (let i = 0; i < findLoopIterations; i += 1) {
      this.findLoops(new LoopStructureGraph());
    }
    this.lsg.calculateNestingLevel();
    return [this.lsg.numLoops(), this.cfg.numNodes()];
  }
}

class Havlak extends Benchmark {
  innerBenchmarkLoop(innerIterations) {
    const [numLoops, numNodes] = new LoopTesterApp().run(innerIterations, 50, 10, 10, 5);
    if (innerIterations === 15000) return numLoops === 46602 && numNodes === 5213;
    if (innerIterations === 1500) return numLoops === 6102 && numNodes === 5213;
    if (innerIterations === 150) return numLoops === 2052 && numNodes === 5213;
    if (innerIterations === 15) return numLoops === 1647 && numNodes === 5213;
    if (innerIterations === 1) return numLoops === 1605 && numNodes === 5213;
    console.error(`No verification result for ${innerIterations}; got ${numLoops}, ${numNodes}`);
    return false;
  }
}

// === AWFY HARNESS ===
runBenchmark('Havlak', Havlak, 9, 1, 5, 1);
