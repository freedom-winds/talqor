namespace Awfy.Benchmarks
{
    public sealed class Permute : IBenchmark
    {
        private int _count;
        private int[] _v;

        private void RunPermute(int n)
        {
            _count++;
            if (n != 0)
            {
                int n1 = n - 1;
                RunPermute(n1);
                for (int i = n1; i >= 0; i--)
                {
                    Swap(n1, i);
                    RunPermute(n1);
                    Swap(n1, i);
                }
            }
        }

        private void Swap(int i, int j)
        {
            int tmp = _v[i];
            _v[i] = _v[j];
            _v[j] = tmp;
        }

        private int Benchmark()
        {
            _count = 0;
            _v = new int[6];
            RunPermute(6);
            return _count;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (Benchmark() != 8660)
                {
                    return false;
                }
            }
            return true;
        }
    }
}
