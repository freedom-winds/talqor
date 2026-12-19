using System;

namespace Awfy.Benchmarks
{
    public sealed class Mandelbrot : IBenchmark
    {
        public bool InnerBenchmarkLoop(int innerIterations)
        {
            return VerifyResult(RunMandelbrot(innerIterations), innerIterations);
        }

        private static bool VerifyResult(int result, int innerIterations)
        {
            if (innerIterations == 500)
            {
                return result == 191;
            }
            if (innerIterations == 750)
            {
                return result == 50;
            }
            if (innerIterations == 1)
            {
                return result == 128;
            }
            Console.WriteLine($"No verification result for {innerIterations} found");
            Console.WriteLine($"Result is: {result}");
            return false;
        }

        private static int RunMandelbrot(int size)
        {
            int sum = 0;
            int byteAcc = 0;
            int bitNum = 0;
            int y = 0;

            while (y < size)
            {
                double ci = (2.0 * y / size) - 1.0;
                int x = 0;

                while (x < size)
                {
                    double zr = 0.0;
                    double zrzr = 0.0;
                    double zi = 0.0;
                    double zizi = 0.0;
                    double cr = (2.0 * x / size) - 1.5;

                    int z = 0;
                    bool notDone = true;
                    int escape = 0;
                    while (notDone && z < 50)
                    {
                        zr = zrzr - zizi + cr;
                        zi = (2.0 * zr * zi) + ci;

                        zrzr = zr * zr;
                        zizi = zi * zi;

                        if (zrzr + zizi > 4.0)
                        {
                            notDone = false;
                            escape = 1;
                        }
                        z++;
                    }

                    byteAcc = (byteAcc << 1) + escape;
                    bitNum++;

                    if (bitNum == 8)
                    {
                        sum ^= byteAcc;
                        byteAcc = 0;
                        bitNum = 0;
                    }
                    else if (x == size - 1)
                    {
                        byteAcc <<= (8 - bitNum);
                        sum ^= byteAcc;
                        byteAcc = 0;
                        bitNum = 0;
                    }
                    x++;
                }
                y++;
            }
            return sum;
        }
    }
}
