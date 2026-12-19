using System;

namespace Awfy.Benchmarks
{
    public sealed class Havlak : IBenchmark
    {
        private const int InitialVectorSize = 10;
        private const int Unvisited = 2147483647;
        private const int MaxNonBackPreds = 32 * 1024;

        private sealed class SomVector<T>
        {
            private T[] _storage;
            private int _firstIdx;
            private int _lastIdx;

            public SomVector(int size = 0)
            {
                _storage = (size > 0) ? new T[size] : Array.Empty<T>();
            }

            public T At(int idx)
            {
                if (idx < 0 || idx >= _storage.Length)
                {
                    return default;
                }
                return _storage[idx];
            }

            public void AtPut(int idx, T val)
            {
                if (_storage.Length == 0)
                {
                    _storage = new T[Math.Max(idx + 1, InitialVectorSize)];
                }
                else if (idx >= _storage.Length)
                {
                    int newLen = _storage.Length;
                    while (newLen <= idx)
                    {
                        newLen *= 2;
                    }
                    Array.Resize(ref _storage, newLen);
                }
                _storage[idx] = val;
                if (_lastIdx < idx + 1)
                {
                    _lastIdx = idx + 1;
                }
            }

            public void Append(T elem)
            {
                if (_storage.Length == 0)
                {
                    _storage = new T[InitialVectorSize];
                }
                else if (_lastIdx >= _storage.Length)
                {
                    Array.Resize(ref _storage, _storage.Length * 2);
                }
                _storage[_lastIdx] = elem;
                _lastIdx++;
            }

            public bool IsEmpty => _lastIdx == _firstIdx;
            public int Size => _lastIdx - _firstIdx;

            public T RemoveFirst()
            {
                if (IsEmpty)
                {
                    return default;
                }
                _firstIdx++;
                return _storage[_firstIdx - 1];
            }

            public void RemoveAll()
            {
                _firstIdx = 0;
                _lastIdx = 0;
                Array.Clear(_storage, 0, _storage.Length);
            }

            public void ForEach(Action<T> fn)
            {
                for (int i = _firstIdx; i < _lastIdx; i++)
                {
                    fn(_storage[i]);
                }
            }

            public bool HasSome(Func<T, bool> pred)
            {
                for (int i = _firstIdx; i < _lastIdx; i++)
                {
                    if (pred(_storage[i]))
                    {
                        return true;
                    }
                }
                return false;
            }
        }

        private sealed class SomIntSet
        {
            private readonly SomVector<int> _items;

            public SomIntSet(int size = InitialVectorSize)
            {
                _items = new SomVector<int>(size);
            }

            public int Size => _items.Size;

            public bool Contains(int val)
            {
                return _items.HasSome(it => it == val);
            }

            public void Add(int val)
            {
                if (!Contains(val))
                {
                    _items.Append(val);
                }
            }

            public void ForEach(Action<int> fn) => _items.ForEach(fn);
        }

        private sealed class SomIdentitySet<T> where T : class
        {
            private readonly SomVector<T> _items;

            public SomIdentitySet(int size = InitialVectorSize)
            {
                _items = new SomVector<T>(size);
            }

            public bool Contains(T obj)
            {
                return _items.HasSome(it => ReferenceEquals(it, obj));
            }

            public void Add(T obj)
            {
                if (!Contains(obj))
                {
                    _items.Append(obj);
                }
            }

            public void ForEach(Action<T> fn) => _items.ForEach(fn);
        }

        private sealed class SomIdentityDict
        {
            private sealed class Entry
            {
                public int Hash;
                public BasicBlock Key;
                public int Value;
                public Entry Next;
            }

            private Entry[] _buckets;
            private int _size;

            public SomIdentityDict(int capacity = 16)
            {
                _buckets = new Entry[capacity];
            }

            private static int ComputeHash(BasicBlock key)
            {
                if (key == null)
                {
                    return 0;
                }
                uint h = unchecked((uint)key.CustomHash());
                return unchecked((int)(h ^ (h >> 16)));
            }

            private int BucketIdx(int hash)
            {
                return (_buckets.Length - 1) & hash;
            }

            private void Resize()
            {
                int oldLen = _buckets.Length;
                Entry[] oldBuckets = _buckets;
                _buckets = new Entry[oldLen * 2];
                int newMask = _buckets.Length - 1;
                for (int i = 0; i < oldLen; i++)
                {
                    Entry current = oldBuckets[i];
                    if (current == null)
                    {
                        continue;
                    }
                    if (current.Next == null)
                    {
                        _buckets[current.Hash & newMask] = current;
                    }
                    else
                    {
                        Entry loHead = null;
                        Entry loTail = null;
                        Entry hiHead = null;
                        Entry hiTail = null;
                        while (current != null)
                        {
                            if ((current.Hash & oldLen) == 0)
                            {
                                if (loTail == null)
                                {
                                    loHead = current;
                                }
                                else
                                {
                                    loTail.Next = current;
                                }
                                loTail = current;
                            }
                            else
                            {
                                if (hiTail == null)
                                {
                                    hiHead = current;
                                }
                                else
                                {
                                    hiTail.Next = current;
                                }
                                hiTail = current;
                            }
                            current = current.Next;
                        }
                        if (loTail != null)
                        {
                            loTail.Next = null;
                            _buckets[i] = loHead;
                        }
                        if (hiTail != null)
                        {
                            hiTail.Next = null;
                            _buckets[i + oldLen] = hiHead;
                        }
                    }
                }
            }

            public int At(BasicBlock key)
            {
                int hash = ComputeHash(key);
                Entry e = _buckets[BucketIdx(hash)];
                while (e != null)
                {
                    if (e.Hash == hash && ReferenceEquals(e.Key, key))
                    {
                        return e.Value;
                    }
                    e = e.Next;
                }
                return 0;
            }

            public void AtPut(BasicBlock key, int value)
            {
                int hash = ComputeHash(key);
                int idx = BucketIdx(hash);
                Entry current = _buckets[idx];
                if (current == null)
                {
                    _buckets[idx] = new Entry { Hash = hash, Key = key, Value = value };
                    _size++;
                }
                else
                {
                    while (true)
                    {
                        if (current.Hash == hash && ReferenceEquals(current.Key, key))
                        {
                            current.Value = value;
                            return;
                        }
                        if (current.Next == null)
                        {
                            _size++;
                            current.Next = new Entry { Hash = hash, Key = key, Value = value };
                            break;
                        }
                        current = current.Next;
                    }
                }
                if (_size > _buckets.Length)
                {
                    Resize();
                }
            }

            public void RemoveAll()
            {
                Array.Clear(_buckets, 0, _buckets.Length);
                _size = 0;
            }
        }

        private enum BasicBlockClass
        {
            Top = 0,
            NonHeader = 1,
            Reducible = 2,
            Self = 3,
            Irreducible = 4,
            Dead = 5,
            Last = 6,
        }

        private sealed class BasicBlock
        {
            public readonly int Name;
            public readonly SomVector<BasicBlock> InEdges = new SomVector<BasicBlock>(2);
            public readonly SomVector<BasicBlock> OutEdges = new SomVector<BasicBlock>(2);

            public BasicBlock(int bbName)
            {
                Name = bbName;
            }

            public int GetNumPred() => InEdges.Size;
            public void AddOutEdge(BasicBlock to) => OutEdges.Append(to);
            public void AddInEdge(BasicBlock from) => InEdges.Append(from);
            public int CustomHash() => Name;
        }

        private sealed class BasicBlockEdge
        {
            public readonly BasicBlock From;
            public readonly BasicBlock To;

            public BasicBlockEdge(BasicBlock f, BasicBlock t)
            {
                From = f;
                To = t;
                From.AddOutEdge(To);
                To.AddInEdge(From);
            }
        }

        private sealed class ControlFlowGraph
        {
            public BasicBlock StartBasicBlock;
            public readonly SomVector<BasicBlock> BasicBlocks = new SomVector<BasicBlock>();
            public readonly SomVector<BasicBlockEdge> EdgeList = new SomVector<BasicBlockEdge>();

            public BasicBlock CreateNode(int name)
            {
                BasicBlock node = BasicBlocks.At(name);
                if (node == null)
                {
                    node = new BasicBlock(name);
                    BasicBlocks.AtPut(name, node);
                }
                if (NumNodes() == 1)
                {
                    StartBasicBlock = node;
                }
                return node;
            }

            public void AddEdge(int fromName, int toName)
            {
                BasicBlock from = CreateNode(fromName);
                BasicBlock to = CreateNode(toName);
                EdgeList.Append(new BasicBlockEdge(from, to));
            }

            public int NumNodes() => BasicBlocks.Size;
        }

        private sealed class SimpleLoop
        {
            public readonly bool IsReducible;
            public SimpleLoop Parent;
            public bool IsRoot;
            public int NestingLevel;
            public int DepthLevel;
            public int Counter;
            public readonly SomIdentitySet<BasicBlock> BasicBlocks = new SomIdentitySet<BasicBlock>();
            public readonly SomIdentitySet<SimpleLoop> Children = new SomIdentitySet<SimpleLoop>();
            public readonly BasicBlock Header;

            public SimpleLoop(BasicBlock bb, bool reducible)
            {
                IsReducible = reducible;
                Header = bb;
                if (bb != null)
                {
                    BasicBlocks.Add(bb);
                }
            }

            public void AddNode(BasicBlock bb) => BasicBlocks.Add(bb);
            public void AddChildLoop(SimpleLoop loop) => Children.Add(loop);

            public void SetParent(SimpleLoop p)
            {
                Parent = p;
                Parent.AddChildLoop(this);
            }

            public void SetNestingLevel(int level)
            {
                NestingLevel = level;
                if (level == 0)
                {
                    IsRoot = true;
                }
            }
        }

        private sealed class LoopStructureGraph
        {
            private int _loopCounter;
            private readonly SomVector<SimpleLoop> _loops = new SomVector<SimpleLoop>();
            private readonly SimpleLoop _root;

            public LoopStructureGraph()
            {
                _root = new SimpleLoop(null, true);
                _root.SetNestingLevel(0);
                _root.Counter = _loopCounter;
                _loopCounter++;
                _loops.Append(_root);
            }

            private void CalculateNestingLevelRec(SimpleLoop loop, int depth)
            {
                loop.DepthLevel = depth;
                loop.Children.ForEach(child =>
                {
                    CalculateNestingLevelRec(child, depth + 1);
                    loop.SetNestingLevel(Math.Max(loop.NestingLevel, 1 + child.NestingLevel));
                });
            }

            public SimpleLoop CreateNewLoop(BasicBlock bb, bool isReducible)
            {
                SimpleLoop loop = new SimpleLoop(bb, isReducible);
                loop.Counter = _loopCounter;
                _loopCounter++;
                _loops.Append(loop);
                return loop;
            }

            public void CalculateNestingLevel()
            {
                _loops.ForEach(loop =>
                {
                    if (!loop.IsRoot && loop.Parent == null)
                    {
                        loop.SetParent(_root);
                    }
                });
                CalculateNestingLevelRec(_root, 0);
            }

            public int NumLoops() => _loops.Size;
        }

        private sealed class UnionFindNode
        {
            public UnionFindNode Parent;
            public BasicBlock BB;
            public int DfsNumber;
            public SimpleLoop Loop;

            public void InitNode(BasicBlock block, int dfsNum)
            {
                Parent = this;
                BB = block;
                DfsNumber = dfsNum;
                Loop = null;
            }

            public UnionFindNode FindSet()
            {
                SomVector<UnionFindNode> nodeList = new SomVector<UnionFindNode>();
                UnionFindNode node = this;
                while (!ReferenceEquals(node, node.Parent))
                {
                    if (!ReferenceEquals(node.Parent, node.Parent.Parent))
                    {
                        nodeList.Append(node);
                    }
                    node = node.Parent;
                }
                nodeList.ForEach(item => item.UnionWith(node));
                return node;
            }

            public void UnionWith(UnionFindNode other) => Parent = other;
        }

        private sealed class HavlakLoopFinder
        {
            private readonly ControlFlowGraph _cfg;
            private readonly LoopStructureGraph _lsg;
            private readonly SomVector<SomIntSet> _nonBackPreds = new SomVector<SomIntSet>();
            private readonly SomVector<SomVector<int>> _backPreds = new SomVector<SomVector<int>>();
            private readonly SomIdentityDict _number = new SomIdentityDict();
            private int _maxSize;
            private int[] _header = Array.Empty<int>();
            private BasicBlockClass[] _type = Array.Empty<BasicBlockClass>();
            private int[] _last = Array.Empty<int>();
            private UnionFindNode[] _nodes = Array.Empty<UnionFindNode>();

            public HavlakLoopFinder(ControlFlowGraph cfg, LoopStructureGraph lsg)
            {
                _cfg = cfg;
                _lsg = lsg;
            }

            private bool IsAncestor(int w, int v) => w <= v && v <= _last[w];

            private int DoDfs(BasicBlock currentNode, int current)
            {
                _nodes[current].InitNode(currentNode, current);
                _number.AtPut(currentNode, current);
                int lastId = current;
                currentNode.OutEdges.ForEach(target =>
                {
                    if (_number.At(target) == Unvisited)
                    {
                        lastId = DoDfs(target, lastId + 1);
                    }
                });
                _last[current] = lastId;
                return lastId;
            }

            private void InitAllNodes()
            {
                _cfg.BasicBlocks.ForEach(bb => _number.AtPut(bb, Unvisited));
                DoDfs(_cfg.StartBasicBlock, 0);
            }

            private void ProcessEdges(BasicBlock nodeW, int w)
            {
                if (nodeW.GetNumPred() <= 0)
                {
                    return;
                }
                nodeW.InEdges.ForEach(nodeV =>
                {
                    int v = _number.At(nodeV);
                    if (v != Unvisited)
                    {
                        if (IsAncestor(w, v))
                        {
                            _backPreds.At(w).Append(v);
                        }
                        else
                        {
                            _nonBackPreds.At(w).Add(v);
                        }
                    }
                });
            }

            private void IdentifyEdges(int size)
            {
                for (int w = 0; w < size; w++)
                {
                    _header[w] = 0;
                    _type[w] = BasicBlockClass.NonHeader;
                    BasicBlock nodeW = _nodes[w].BB;
                    if (nodeW == null)
                    {
                        _type[w] = BasicBlockClass.Dead;
                    }
                    else
                    {
                        ProcessEdges(nodeW, w);
                    }
                }
            }

            private void StepD(int w, SomVector<UnionFindNode> nodePool)
            {
                _backPreds.At(w).ForEach(v =>
                {
                    if (v != w)
                    {
                        nodePool.Append(_nodes[v].FindSet());
                    }
                    else
                    {
                        _type[w] = BasicBlockClass.Self;
                    }
                });
            }

            private void StepEProcessNonBackPreds(
                int w,
                SomVector<UnionFindNode> nodePool,
                SomVector<UnionFindNode> workList,
                UnionFindNode x)
            {
                _nonBackPreds.At(x.DfsNumber).ForEach(i =>
                {
                    UnionFindNode y = _nodes[i];
                    UnionFindNode ydash = y.FindSet();
                    if (!IsAncestor(w, ydash.DfsNumber))
                    {
                        _type[w] = BasicBlockClass.Irreducible;
                        _nonBackPreds.At(w).Add(ydash.DfsNumber);
                    }
                    else if (ydash.DfsNumber != w)
                    {
                        if (!nodePool.HasSome(e => ReferenceEquals(e, ydash)))
                        {
                            workList.Append(ydash);
                            nodePool.Append(ydash);
                        }
                    }
                });
            }

            private void SetLoopAttributes(int w, SomVector<UnionFindNode> nodePool, SimpleLoop loop)
            {
                _nodes[w].Loop = loop;
                nodePool.ForEach(node =>
                {
                    _header[node.DfsNumber] = w;
                    node.UnionWith(_nodes[w]);
                    if (node.Loop != null)
                    {
                        node.Loop.SetParent(loop);
                    }
                    else
                    {
                        loop.AddNode(node.BB);
                    }
                });
            }

            public void FindLoops()
            {
                if (_cfg.StartBasicBlock == null)
                {
                    return;
                }
                int size = _cfg.NumNodes();
                _nonBackPreds.RemoveAll();
                _backPreds.RemoveAll();
                _number.RemoveAll();

                if (size > _maxSize)
                {
                    _header = new int[size];
                    _type = new BasicBlockClass[size];
                    _last = new int[size];
                    _nodes = new UnionFindNode[size];
                    _maxSize = size;
                }

                for (int i = 0; i < size; i++)
                {
                    _nonBackPreds.Append(new SomIntSet());
                    _backPreds.Append(new SomVector<int>());
                    _nodes[i] = new UnionFindNode();
                }

                InitAllNodes();
                IdentifyEdges(size);
                _header[0] = 0;

                for (int w = size - 1; w >= 0; w--)
                {
                    SomVector<UnionFindNode> nodePool = new SomVector<UnionFindNode>();
                    BasicBlock nodeW = _nodes[w].BB;
                    if (nodeW != null)
                    {
                        StepD(w, nodePool);
                        SomVector<UnionFindNode> workList = new SomVector<UnionFindNode>();
                        nodePool.ForEach(n => workList.Append(n));
                        if (nodePool.Size != 0)
                        {
                            _type[w] = BasicBlockClass.Reducible;
                        }
                        while (!workList.IsEmpty)
                        {
                            UnionFindNode x = workList.RemoveFirst();
                            if (_nonBackPreds.At(x.DfsNumber).Size > MaxNonBackPreds)
                            {
                                return;
                            }
                            StepEProcessNonBackPreds(w, nodePool, workList, x);
                        }
                    }
                    if (nodePool.Size > 0 || _type[w] == BasicBlockClass.Self)
                    {
                        SimpleLoop loop = _lsg.CreateNewLoop(nodeW, _type[w] != BasicBlockClass.Irreducible);
                        SetLoopAttributes(w, nodePool, loop);
                    }
                }
            }
        }

        private readonly struct LoopResult
        {
            public readonly int NumLoops;
            public readonly int NumNodes;

            public LoopResult(int numLoops, int numNodes)
            {
                NumLoops = numLoops;
                NumNodes = numNodes;
            }
        }

        private sealed class LoopTesterApp
        {
            private readonly ControlFlowGraph _cfg = new ControlFlowGraph();
            private readonly LoopStructureGraph _lsg = new LoopStructureGraph();

            public LoopTesterApp()
            {
                _cfg.CreateNode(0);
            }

            private int BuildDiamond(int start)
            {
                _cfg.AddEdge(start, start + 1);
                _cfg.AddEdge(start, start + 2);
                _cfg.AddEdge(start + 1, start + 3);
                _cfg.AddEdge(start + 2, start + 3);
                return start + 3;
            }

            private void BuildConnect(int start, int end) => _cfg.AddEdge(start, end);

            private int BuildStraight(int start, int n)
            {
                for (int i = 0; i < n; i++)
                {
                    BuildConnect(start + i, start + i + 1);
                }
                return start + n;
            }

            private int BuildBaseLoop(int from)
            {
                int header = BuildStraight(from, 1);
                int diamond1 = BuildDiamond(header);
                int d11 = BuildStraight(diamond1, 1);
                int diamond2 = BuildDiamond(d11);
                int footer = BuildStraight(diamond2, 1);
                BuildConnect(diamond2, d11);
                BuildConnect(diamond1, header);
                BuildConnect(footer, from);
                footer = BuildStraight(footer, 1);
                return footer;
            }

            private void ConstructSimpleCfg()
            {
                _cfg.CreateNode(0);
                BuildBaseLoop(0);
                _cfg.CreateNode(1);
                _cfg.AddEdge(0, 2);
            }

            private void ConstructCfg(int parLoops, int pparLoops, int ppparLoops)
            {
                int n = 2;
                for (int p = 0; p < parLoops; p++)
                {
                    _cfg.CreateNode(n + 1);
                    BuildConnect(2, n + 1);
                    n++;
                    for (int pp = 0; pp < pparLoops; pp++)
                    {
                        int top = n;
                        n = BuildStraight(n, 1);
                        for (int ppp = 0; ppp < ppparLoops; ppp++)
                        {
                            n = BuildBaseLoop(n);
                        }
                        int bottom = BuildStraight(n, 1);
                        BuildConnect(n, top);
                        n = bottom;
                    }
                    BuildConnect(n, 1);
                }
            }

            private void FindLoops(LoopStructureGraph loopStructure)
            {
                HavlakLoopFinder finder = new HavlakLoopFinder(_cfg, loopStructure);
                finder.FindLoops();
            }

            private void AddDummyLoops(int numDummyLoops)
            {
                for (int i = 0; i < numDummyLoops; i++)
                {
                    FindLoops(_lsg);
                }
            }

            public LoopResult Run(int numDummyLoops, int findLoopIterations, int parLoops, int pparLoops, int ppparLoops)
            {
                ConstructSimpleCfg();
                AddDummyLoops(numDummyLoops);
                ConstructCfg(parLoops, pparLoops, ppparLoops);
                FindLoops(_lsg);
                for (int i = 0; i < findLoopIterations; i++)
                {
                    LoopStructureGraph scratch = new LoopStructureGraph();
                    FindLoops(scratch);
                }
                _lsg.CalculateNestingLevel();
                return new LoopResult(_lsg.NumLoops(), _cfg.NumNodes());
            }
        }

        private static bool VerifyCounts(LoopResult res, int innerIterations)
        {
            if (innerIterations == 15000) return res.NumLoops == 46602 && res.NumNodes == 5213;
            if (innerIterations == 1500) return res.NumLoops == 6102 && res.NumNodes == 5213;
            if (innerIterations == 150) return res.NumLoops == 2052 && res.NumNodes == 5213;
            if (innerIterations == 15) return res.NumLoops == 1647 && res.NumNodes == 5213;
            if (innerIterations == 1) return res.NumLoops == 1605 && res.NumNodes == 5213;
            Console.Error.WriteLine($"No verification result for {innerIterations} found; got {res.NumLoops}, {res.NumNodes}");
            return false;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            LoopTesterApp app = new LoopTesterApp();
            LoopResult res = app.Run(innerIterations, 50, 10, 10, 5);
            return VerifyCounts(res, innerIterations);
        }
    }
}
