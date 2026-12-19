using System;

namespace Awfy.Benchmarks
{
    public sealed class Sieve : IBenchmark
    {
        private static int RunSieve(bool[] flags, int size)
        {
            int primeCount = 0;
            for (int i = 2; i <= size; i++)
            {
                if (flags[i - 1])
                {
                    primeCount++;
                    int k = i + i;
                    while (k <= size)
                    {
                        flags[k - 1] = false;
                        k += i;
                    }
                }
            }
            return primeCount;
        }

        private static int Benchmark()
        {
            const int numFlags = 5000;
            bool[] flags = new bool[numFlags];
            Array.Fill(flags, true);
            return RunSieve(flags, numFlags);
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (Benchmark() != 669)
                {
                    return false;
                }
            }
            return true;
        }
    }
}
