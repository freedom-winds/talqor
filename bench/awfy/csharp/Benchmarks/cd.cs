using System;
using System.Collections.Generic;

namespace Awfy.Benchmarks
{
    public sealed class CD : IBenchmark
    {
        private const double MinX = 0.0;
        private const double MinY = 0.0;
        private const double MaxX = 1000.0;
        private const double MaxY = 1000.0;
        private const double MinZ = 0.0;
        private const double MaxZ = 10.0;
        private const double ProximityRadius = 1.0;
        private const double GoodVoxelSize = ProximityRadius * 2.0;

        private static int CompareNumbers(double a, double b)
        {
            if (a == b) return 0;
            if (a < b) return -1;
            if (a > b) return 1;
            return (a == a) ? 1 : -1;
        }

        private interface IOrdered<T>
        {
            int CompareTo(T other);
        }

        private readonly struct Vector2D : IOrdered<Vector2D>
        {
            public readonly double X;
            public readonly double Y;

            public Vector2D(double x, double y)
            {
                X = x;
                Y = y;
            }

            public Vector2D Plus(Vector2D other) => new Vector2D(X + other.X, Y + other.Y);
            public Vector2D Minus(Vector2D other) => new Vector2D(X - other.X, Y - other.Y);

            public int CompareTo(Vector2D other)
            {
                int res = CompareNumbers(X, other.X);
                return (res != 0) ? res : CompareNumbers(Y, other.Y);
            }
        }

        private readonly struct Vector3D
        {
            public readonly double X;
            public readonly double Y;
            public readonly double Z;

            public Vector3D(double x, double y, double z)
            {
                X = x;
                Y = y;
                Z = z;
            }

            public Vector3D Plus(Vector3D other) => new Vector3D(X + other.X, Y + other.Y, Z + other.Z);
            public Vector3D Minus(Vector3D other) => new Vector3D(X - other.X, Y - other.Y, Z - other.Z);
            public double Dot(Vector3D other) => X * other.X + Y * other.Y + Z * other.Z;
            public double SquaredMagnitude() => Dot(this);
            public double Magnitude() => Math.Sqrt(SquaredMagnitude());
            public Vector3D Times(double amount) => new Vector3D(X * amount, Y * amount, Z * amount);
        }

        private static readonly Vector2D Horizontal = new Vector2D(GoodVoxelSize, 0.0);
        private static readonly Vector2D Vertical = new Vector2D(0.0, GoodVoxelSize);

        private enum Color
        {
            Red,
            Black,
        }

        private sealed class RedBlackTree<K, V> where K : struct, IOrdered<K>
        {
            private sealed class Node
            {
                public readonly K Key;
                public V Value;
                public Node Left;
                public Node Right;
                public Node Parent;
                public Color Color = Color.Red;

                public Node(K key, V value)
                {
                    Key = key;
                    Value = value;
                }
            }

            private readonly struct InsertResult
            {
                public readonly bool IsNewEntry;
                public readonly Node NewNode;
                public readonly V OldValue;
                public readonly bool HasOld;

                public InsertResult(bool isNewEntry, Node newNode, V oldValue, bool hasOld)
                {
                    IsNewEntry = isNewEntry;
                    NewNode = newNode;
                    OldValue = oldValue;
                    HasOld = hasOld;
                }
            }

            private Node _root;

            private static Node TreeMinimum(Node x)
            {
                Node current = x;
                while (current.Left != null)
                {
                    current = current.Left;
                }
                return current;
            }

            private static Node Successor(Node x)
            {
                if (x.Right != null)
                {
                    return TreeMinimum(x.Right);
                }
                Node y = x.Parent;
                while (y != null && ReferenceEquals(x, y.Right))
                {
                    x = y;
                    y = y.Parent;
                }
                return y;
            }

            private Node FindNode(K key)
            {
                Node current = _root;
                while (current != null)
                {
                    int cmp = key.CompareTo(current.Key);
                    if (cmp == 0)
                    {
                        return current;
                    }
                    current = (cmp < 0) ? current.Left : current.Right;
                }
                return null;
            }

            private InsertResult TreeInsert(K key, V value)
            {
                Node y = null;
                Node x = _root;
                while (x != null)
                {
                    y = x;
                    int cmp = key.CompareTo(x.Key);
                    if (cmp < 0)
                    {
                        x = x.Left;
                    }
                    else if (cmp > 0)
                    {
                        x = x.Right;
                    }
                    else
                    {
                        V oldVal = x.Value;
                        x.Value = value;
                        return new InsertResult(false, null, oldVal, true);
                    }
                }
                Node z = new Node(key, value) { Parent = y };
                if (y == null)
                {
                    _root = z;
                }
                else if (key.CompareTo(y.Key) < 0)
                {
                    y.Left = z;
                }
                else
                {
                    y.Right = z;
                }
                return new InsertResult(true, z, default, false);
            }

            private void LeftRotate(Node x)
            {
                Node y = x.Right;
                x.Right = y.Left;
                if (y.Left != null)
                {
                    y.Left.Parent = x;
                }
                y.Parent = x.Parent;
                if (x.Parent == null)
                {
                    _root = y;
                }
                else if (ReferenceEquals(x, x.Parent.Left))
                {
                    x.Parent.Left = y;
                }
                else
                {
                    x.Parent.Right = y;
                }
                y.Left = x;
                x.Parent = y;
            }

            private void RightRotate(Node y)
            {
                Node x = y.Left;
                y.Left = x.Right;
                if (x.Right != null)
                {
                    x.Right.Parent = y;
                }
                x.Parent = y.Parent;
                if (y.Parent == null)
                {
                    _root = x;
                }
                else if (ReferenceEquals(y, y.Parent.Left))
                {
                    y.Parent.Left = x;
                }
                else
                {
                    y.Parent.Right = x;
                }
                x.Right = y;
                y.Parent = x;
            }

            private void RemoveFixup(Node x, Node xParent)
            {
                while (!ReferenceEquals(x, _root) && (x == null || x.Color == Color.Black))
                {
                    if (ReferenceEquals(x, xParent.Left))
                    {
                        Node w = xParent.Right;
                        if (w.Color == Color.Red)
                        {
                            w.Color = Color.Black;
                            xParent.Color = Color.Red;
                            LeftRotate(xParent);
                            w = xParent.Right;
                        }
                        if ((w.Left == null || w.Left.Color == Color.Black) &&
                            (w.Right == null || w.Right.Color == Color.Black))
                        {
                            w.Color = Color.Red;
                            x = xParent;
                            xParent = x.Parent;
                        }
                        else
                        {
                            if (w.Right == null || w.Right.Color == Color.Black)
                            {
                                w.Left.Color = Color.Black;
                                w.Color = Color.Red;
                                RightRotate(w);
                                w = xParent.Right;
                            }
                            w.Color = xParent.Color;
                            xParent.Color = Color.Black;
                            if (w.Right != null)
                            {
                                w.Right.Color = Color.Black;
                            }
                            LeftRotate(xParent);
                            x = _root;
                            xParent = x.Parent;
                        }
                    }
                    else
                    {
                        Node w = xParent.Left;
                        if (w.Color == Color.Red)
                        {
                            w.Color = Color.Black;
                            xParent.Color = Color.Red;
                            RightRotate(xParent);
                            w = xParent.Left;
                        }
                        if ((w.Right == null || w.Right.Color == Color.Black) &&
                            (w.Left == null || w.Left.Color == Color.Black))
                        {
                            w.Color = Color.Red;
                            x = xParent;
                            xParent = x.Parent;
                        }
                        else
                        {
                            if (w.Left == null || w.Left.Color == Color.Black)
                            {
                                w.Right.Color = Color.Black;
                                w.Color = Color.Red;
                                LeftRotate(w);
                                w = xParent.Left;
                            }
                            w.Color = xParent.Color;
                            xParent.Color = Color.Black;
                            if (w.Left != null)
                            {
                                w.Left.Color = Color.Black;
                            }
                            RightRotate(xParent);
                            x = _root;
                            xParent = x.Parent;
                        }
                    }
                }
                if (x != null)
                {
                    x.Color = Color.Black;
                }
            }

            public bool Put(K key, V value, out V oldValue)
            {
                InsertResult res = TreeInsert(key, value);
                if (!res.IsNewEntry)
                {
                    oldValue = res.OldValue;
                    return res.HasOld;
                }
                Node x = res.NewNode;
                while (!ReferenceEquals(x, _root) && x.Parent.Color == Color.Red)
                {
                    if (ReferenceEquals(x.Parent, x.Parent.Parent.Left))
                    {
                        Node y = x.Parent.Parent.Right;
                        if (y != null && y.Color == Color.Red)
                        {
                            x.Parent.Color = Color.Black;
                            y.Color = Color.Black;
                            x.Parent.Parent.Color = Color.Red;
                            x = x.Parent.Parent;
                        }
                        else
                        {
                            if (ReferenceEquals(x, x.Parent.Right))
                            {
                                x = x.Parent;
                                LeftRotate(x);
                            }
                            x.Parent.Color = Color.Black;
                            x.Parent.Parent.Color = Color.Red;
                            RightRotate(x.Parent.Parent);
                        }
                    }
                    else
                    {
                        Node y = x.Parent.Parent.Left;
                        if (y != null && y.Color == Color.Red)
                        {
                            x.Parent.Color = Color.Black;
                            y.Color = Color.Black;
                            x.Parent.Parent.Color = Color.Red;
                            x = x.Parent.Parent;
                        }
                        else
                        {
                            if (ReferenceEquals(x, x.Parent.Left))
                            {
                                x = x.Parent;
                                RightRotate(x);
                            }
                            x.Parent.Color = Color.Black;
                            x.Parent.Parent.Color = Color.Red;
                            LeftRotate(x.Parent.Parent);
                        }
                    }
                }
                _root.Color = Color.Black;
                oldValue = default;
                return false;
            }

            public bool Remove(K key, out V removed)
            {
                Node z = FindNode(key);
                if (z == null)
                {
                    removed = default;
                    return false;
                }
                Node y = (z.Left == null || z.Right == null) ? z : Successor(z);
                Node x = (y.Left != null) ? y.Left : y.Right;
                Node xParent;
                if (x != null)
                {
                    x.Parent = y.Parent;
                    xParent = x.Parent;
                }
                else
                {
                    xParent = y.Parent;
                }
                if (y.Parent == null)
                {
                    _root = x;
                }
                else if (ReferenceEquals(y, y.Parent.Left))
                {
                    y.Parent.Left = x;
                }
                else
                {
                    y.Parent.Right = x;
                }
                if (!ReferenceEquals(y, z))
                {
                    if (y.Color == Color.Black)
                    {
                        RemoveFixup(x, xParent);
                    }
                    y.Parent = z.Parent;
                    y.Color = z.Color;
                    y.Left = z.Left;
                    y.Right = z.Right;
                    if (z.Left != null)
                    {
                        z.Left.Parent = y;
                    }
                    if (z.Right != null)
                    {
                        z.Right.Parent = y;
                    }
                    if (z.Parent != null)
                    {
                        if (ReferenceEquals(z.Parent.Left, z))
                        {
                            z.Parent.Left = y;
                        }
                        else
                        {
                            z.Parent.Right = y;
                        }
                    }
                    else
                    {
                        _root = y;
                    }
                }
                else if (y.Color == Color.Black)
                {
                    RemoveFixup(x, xParent);
                }
                removed = z.Value;
                return true;
            }

            public bool TryGet(K key, out V value)
            {
                Node n = FindNode(key);
                if (n == null)
                {
                    value = default;
                    return false;
                }
                value = n.Value;
                return true;
            }

            public void ForEach(Action<K, V> fn)
            {
                if (_root == null)
                {
                    return;
                }
                Node current = TreeMinimum(_root);
                while (current != null)
                {
                    fn(current.Key, current.Value);
                    current = Successor(current);
                }
            }
        }

        private readonly struct CallSign : IOrdered<CallSign>
        {
            public readonly int Value;

            public CallSign(int value)
            {
                Value = value;
            }

            public int CompareTo(CallSign other)
            {
                if (Value == other.Value) return 0;
                return (Value < other.Value) ? -1 : 1;
            }
        }

        private readonly struct Collision
        {
            public readonly CallSign AircraftA;
            public readonly CallSign AircraftB;
            public readonly Vector3D Position;

            public Collision(CallSign a, CallSign b, Vector3D pos)
            {
                AircraftA = a;
                AircraftB = b;
                Position = pos;
            }
        }

        private readonly struct Motion
        {
            public readonly CallSign CallSign;
            public readonly Vector3D PosOne;
            public readonly Vector3D PosTwo;

            public Motion(CallSign cs, Vector3D posOne, Vector3D posTwo)
            {
                CallSign = cs;
                PosOne = posOne;
                PosTwo = posTwo;
            }

            public Vector3D Delta() => PosTwo.Minus(PosOne);

            public bool FindIntersection(Motion other, out Vector3D hit)
            {
                Vector3D init1 = PosOne;
                Vector3D init2 = other.PosOne;
                Vector3D vec1 = Delta();
                Vector3D vec2 = other.Delta();
                double radius = ProximityRadius;

                double a = vec2.Minus(vec1).SquaredMagnitude();
                if (a != 0.0)
                {
                    double b = 2.0 * init1.Minus(init2).Dot(vec1.Minus(vec2));
                    double c = -radius * radius + init2.Minus(init1).SquaredMagnitude();
                    double discr = b * b - 4.0 * a * c;
                    if (discr < 0.0)
                    {
                        hit = default;
                        return false;
                    }
                    double v1 = (-b - Math.Sqrt(discr)) / (2.0 * a);
                    double v2 = (-b + Math.Sqrt(discr)) / (2.0 * a);
                    if (v1 <= v2 && ((v1 <= 1.0 && 1.0 <= v2) || (v1 <= 0.0 && 0.0 <= v2) || (0.0 <= v1 && v2 <= 1.0)))
                    {
                        double v = (v1 <= 0.0) ? 0.0 : v1;
                        Vector3D result1 = init1.Plus(vec1.Times(v));
                        Vector3D result2 = init2.Plus(vec2.Times(v));
                        Vector3D result = result1.Plus(result2).Times(0.5);
                        if (result.X >= MinX && result.X <= MaxX &&
                            result.Y >= MinY && result.Y <= MaxY &&
                            result.Z >= MinZ && result.Z <= MaxZ)
                        {
                            hit = result;
                            return true;
                        }
                    }
                    hit = default;
                    return false;
                }

                double dist = init2.Minus(init1).Magnitude();
                if (dist <= radius)
                {
                    hit = init1.Plus(init2).Times(0.5);
                    return true;
                }
                hit = default;
                return false;
            }
        }

        private readonly struct Aircraft
        {
            public readonly CallSign CallSign;
            public readonly Vector3D Position;

            public Aircraft(CallSign cs, Vector3D pos)
            {
                CallSign = cs;
                Position = pos;
            }
        }

        private static bool IsInVoxel(Vector2D voxel, Motion motion)
        {
            if (voxel.X > MaxX || voxel.X < MinX || voxel.Y > MaxY || voxel.Y < MinY)
            {
                return false;
            }
            Vector3D init = motion.PosOne;
            Vector3D fin = motion.PosTwo;
            double vs = GoodVoxelSize;
            double r = ProximityRadius / 2.0;
            double infPos = double.PositiveInfinity;
            double infNeg = -infPos;

            double vx = voxel.X;
            double x0 = init.X;
            double xv = fin.X - init.X;

            double vy = voxel.Y;
            double y0 = init.Y;
            double yv = fin.Y - init.Y;

            double lowX;
            double highX;
            if (xv == 0.0)
            {
                lowX = ((vx - r - x0) < 0.0) ? infNeg : infPos;
                highX = ((vx + vs + r - x0) < 0.0) ? infNeg : infPos;
            }
            else
            {
                lowX = (vx - r - x0) / xv;
                highX = (vx + vs + r - x0) / xv;
            }
            if (xv < 0.0)
            {
                double tmp = lowX;
                lowX = highX;
                highX = tmp;
            }

            double lowY;
            double highY;
            if (yv == 0.0)
            {
                lowY = ((vy - r - y0) < 0.0) ? infNeg : infPos;
                highY = ((vy + vs + r - y0) < 0.0) ? infNeg : infPos;
            }
            else
            {
                lowY = (vy - r - y0) / yv;
                highY = (vy + vs + r - y0) / yv;
            }
            if (yv < 0.0)
            {
                double tmp = lowY;
                lowY = highY;
                highY = tmp;
            }

            bool xOk = (xv == 0.0 && vx <= x0 + r && x0 - r <= vx + vs) ||
                       (lowX <= 1.0 && 1.0 <= highX) ||
                       (lowX <= 0.0 && 0.0 <= highX) ||
                       (0.0 <= lowX && highX <= 1.0);
            bool yOk = (yv == 0.0 && vy <= y0 + r && y0 - r <= vy + vs) ||
                       (lowY <= 1.0 && 1.0 <= highY) ||
                       (lowY <= 0.0 && 0.0 <= highY) ||
                       (0.0 <= lowY && highY <= 1.0);
            bool xyOk = xv == 0.0 || yv == 0.0 ||
                        (lowY <= highX && highX <= highY) ||
                        (lowY <= lowX && lowX <= highY) ||
                        (lowX <= lowY && highY <= highX);
            return xOk && yOk && xyOk;
        }

        private static Vector2D VoxelHash(Vector3D position)
        {
            double xDiv = Math.Floor(position.X / GoodVoxelSize);
            double yDiv = Math.Floor(position.Y / GoodVoxelSize);
            double x = GoodVoxelSize * xDiv;
            double y = GoodVoxelSize * yDiv;
            if (position.X < 0.0) x -= GoodVoxelSize;
            if (position.Y < 0.0) y -= GoodVoxelSize;
            return new Vector2D(x, y);
        }

        private static void PutIntoMap(RedBlackTree<Vector2D, List<Motion>> voxelMap, Vector2D voxel, Motion motion)
        {
            if (!voxelMap.TryGet(voxel, out List<Motion> list))
            {
                list = new List<Motion>();
                voxelMap.Put(voxel, list, out _);
            }
            list.Add(motion);
        }

        private static void Recurse(
            RedBlackTree<Vector2D, List<Motion>> voxelMap,
            RedBlackTree<Vector2D, bool> seen,
            Vector2D nextVoxel,
            Motion motion)
        {
            if (!IsInVoxel(nextVoxel, motion))
            {
                return;
            }
            if (seen.Put(nextVoxel, true, out bool prev) && prev)
            {
                return;
            }
            PutIntoMap(voxelMap, nextVoxel, motion);
            Recurse(voxelMap, seen, nextVoxel.Minus(Horizontal), motion);
            Recurse(voxelMap, seen, nextVoxel.Plus(Horizontal), motion);
            Recurse(voxelMap, seen, nextVoxel.Minus(Vertical), motion);
            Recurse(voxelMap, seen, nextVoxel.Plus(Vertical), motion);
            Recurse(voxelMap, seen, nextVoxel.Minus(Horizontal).Minus(Vertical), motion);
            Recurse(voxelMap, seen, nextVoxel.Minus(Horizontal).Plus(Vertical), motion);
            Recurse(voxelMap, seen, nextVoxel.Plus(Horizontal).Minus(Vertical), motion);
            Recurse(voxelMap, seen, nextVoxel.Plus(Horizontal).Plus(Vertical), motion);
        }

        private static List<List<Motion>> ReduceCollisionSet(List<Motion> motions)
        {
            RedBlackTree<Vector2D, List<Motion>> voxelMap = new RedBlackTree<Vector2D, List<Motion>>();
            for (int i = 0; i < motions.Count; i++)
            {
                Motion motion = motions[i];
                RedBlackTree<Vector2D, bool> seen = new RedBlackTree<Vector2D, bool>();
                Recurse(voxelMap, seen, VoxelHash(motion.PosOne), motion);
            }
            List<List<Motion>> result = new List<List<Motion>>();
            voxelMap.ForEach((_, list) =>
            {
                if (list.Count > 1)
                {
                    result.Add(list);
                }
            });
            return result;
        }

        private sealed class CollisionDetector
        {
            private readonly RedBlackTree<CallSign, Vector3D> _state = new RedBlackTree<CallSign, Vector3D>();

            public List<Collision> HandleNewFrame(List<Aircraft> frame)
            {
                List<Motion> motions = new List<Motion>(frame.Count);
                RedBlackTree<CallSign, bool> seen = new RedBlackTree<CallSign, bool>();

                for (int i = 0; i < frame.Count; i++)
                {
                    Aircraft ac = frame[i];
                    bool hasOld = _state.Put(ac.CallSign, ac.Position, out Vector3D oldPos);
                    Vector3D newPos = ac.Position;
                    seen.Put(ac.CallSign, true, out _);
                    motions.Add(new Motion(ac.CallSign, hasOld ? oldPos : newPos, newPos));
                }

                List<CallSign> toRemove = new List<CallSign>();
                _state.ForEach((key, _) =>
                {
                    if (!seen.TryGet(key, out bool present) || !present)
                    {
                        toRemove.Add(key);
                    }
                });
                for (int i = 0; i < toRemove.Count; i++)
                {
                    _state.Remove(toRemove[i], out _);
                }

                List<List<Motion>> allReduced = ReduceCollisionSet(motions);
                List<Collision> collisions = new List<Collision>();
                for (int k = 0; k < allReduced.Count; k++)
                {
                    List<Motion> reduced = allReduced[k];
                    for (int i = 0; i < reduced.Count; i++)
                    {
                        Motion m1 = reduced[i];
                        for (int j = i + 1; j < reduced.Count; j++)
                        {
                            Motion m2 = reduced[j];
                            if (m1.FindIntersection(m2, out Vector3D hit))
                            {
                                collisions.Add(new Collision(m1.CallSign, m2.CallSign, hit));
                            }
                        }
                    }
                }
                return collisions;
            }
        }

        private sealed class Simulator
        {
            private readonly List<CallSign> _aircraft;

            public Simulator(int numAircraft)
            {
                _aircraft = new List<CallSign>(numAircraft);
                for (int i = 0; i < numAircraft; i++)
                {
                    _aircraft.Add(new CallSign(i));
                }
            }

            public List<Aircraft> Simulate(double time)
            {
                List<Aircraft> frame = new List<Aircraft>(_aircraft.Count);
                for (int i = 0; i < _aircraft.Count; i += 2)
                {
                    frame.Add(new Aircraft(
                        _aircraft[i],
                        new Vector3D(time, Math.Cos(time) * 2.0 + i * 3.0, 10.0)));
                    frame.Add(new Aircraft(
                        _aircraft[i + 1],
                        new Vector3D(time, Math.Sin(time) * 2.0 + i * 3.0, 10.0)));
                }
                return frame;
            }
        }

        private static int RunCd(int numAircraft)
        {
            const int numFrames = 200;
            Simulator simulator = new Simulator(numAircraft);
            CollisionDetector detector = new CollisionDetector();
            int actualCollisions = 0;
            for (int i = 0; i < numFrames; i++)
            {
                double time = i / 10.0;
                actualCollisions += detector.HandleNewFrame(simulator.Simulate(time)).Count;
            }
            return actualCollisions;
        }

        private static bool VerifyCollisions(int actual, int numAircraft)
        {
            if (numAircraft == 1000 || numAircraft == 500) return actual == 14484;
            if (numAircraft == 250) return actual == 10830;
            if (numAircraft == 200) return actual == 8655;
            if (numAircraft == 100) return actual == 4305;
            if (numAircraft == 10) return actual == 390;
            if (numAircraft == 2) return actual == 42;
            Console.Error.WriteLine($"No verification result for {numAircraft} found; got {actual}");
            return false;
        }

        public bool InnerBenchmarkLoop(int numAircraft)
        {
            return VerifyCollisions(RunCd(numAircraft), numAircraft);
        }
    }
}
