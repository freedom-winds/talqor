using Awfy.Som;

namespace Awfy.Benchmarks
{
    public sealed class Storage : IBenchmark
    {
        private int _count;

        private object[] BuildTreeDepth(int depth, Som.Random random)
        {
            _count++;
            if (depth == 1)
            {
                return new object[(random.Next() % 10) + 1];
            }
            object[] arr = new object[4];
            for (int i = 0; i < 4; i++)
            {
                arr[i] = BuildTreeDepth(depth - 1, random);
            }
            return arr;
        }

        private int Benchmark()
        {
            Som.Random random = new Som.Random();
            _count = 0;
            _ = BuildTreeDepth(7, random);
            return _count;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (Benchmark() != 5461)
                {
                    return false;
                }
            }
            return true;
        }
    }
}
