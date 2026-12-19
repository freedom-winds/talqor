namespace Awfy.Benchmarks
{
    public sealed class ListBenchmark : IBenchmark
    {
        private sealed class Element
        {
            public int Val;
            public Element Next;

            public Element(int v)
            {
                Val = v;
            }

            public int Length()
            {
                if (Next == null)
                {
                    return 1;
                }
                return 1 + Next.Length();
            }
        }

        private static Element MakeList(int length)
        {
            if (length == 0)
            {
                return null;
            }
            Element e = new Element(length);
            e.Next = MakeList(length - 1);
            return e;
        }

        private static bool IsShorterThan(Element x, Element y)
        {
            Element xTail = x;
            Element yTail = y;
            while (yTail != null)
            {
                if (xTail == null)
                {
                    return true;
                }
                xTail = xTail.Next;
                yTail = yTail.Next;
            }
            return false;
        }

        private static Element Tail(Element x, Element y, Element z)
        {
            if (IsShorterThan(y, x))
            {
                return Tail(
                    Tail(x.Next, y, z),
                    Tail(y.Next, z, x),
                    Tail(z.Next, x, y));
            }
            return z;
        }

        private static int Benchmark()
        {
            Element x = MakeList(15);
            Element y = MakeList(10);
            Element z = MakeList(6);
            return Tail(x, y, z).Length();
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (Benchmark() != 10)
                {
                    return false;
                }
            }
            return true;
        }
    }
}
