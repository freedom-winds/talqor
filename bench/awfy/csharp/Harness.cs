using System;
using System.Diagnostics;
using System.Globalization;
using System.Runtime.CompilerServices;

namespace Awfy
{
    public interface IBenchmark
    {
        bool InnerBenchmarkLoop(int innerIterations);
    }

    public static class Harness
    {
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static T MakeBenchmark<T>(Func<T> factory)
        {
            return factory();
        }

        public static int RunBenchmark(
            string name,
            Func<IBenchmark> factory,
            string[] args,
            int defaultSamples,
            int defaultWarmup,
            int defaultBatch,
            int defaultInnerParam)
        {
            int samples = defaultSamples;
            int warmup = defaultWarmup;
            int batch = defaultBatch;
            int innerParam = defaultInnerParam;

            if (args.Length > 0 && !int.TryParse(args[0], NumberStyles.Integer, CultureInfo.InvariantCulture, out samples))
            {
                Console.Error.WriteLine($"Invalid AWFY CLI parameters for {name}");
                return 2;
            }
            if (args.Length > 1 && !int.TryParse(args[1], NumberStyles.Integer, CultureInfo.InvariantCulture, out warmup))
            {
                Console.Error.WriteLine($"Invalid AWFY CLI parameters for {name}");
                return 2;
            }
            if (args.Length > 2 && !int.TryParse(args[2], NumberStyles.Integer, CultureInfo.InvariantCulture, out batch))
            {
                Console.Error.WriteLine($"Invalid AWFY CLI parameters for {name}");
                return 2;
            }
            if (args.Length > 3 && !int.TryParse(args[3], NumberStyles.Integer, CultureInfo.InvariantCulture, out innerParam))
            {
                Console.Error.WriteLine($"Invalid AWFY CLI parameters for {name}");
                return 2;
            }

            if (samples < 1 || warmup < 0 || batch < 1 || innerParam < 1)
            {
                Console.Error.WriteLine($"Invalid AWFY CLI parameters for {name}");
                return 2;
            }

            IBenchmark bench = MakeBenchmark(factory);

            for (int w = 0; w < warmup; w++)
            {
                for (int b = 0; b < batch; b++)
                {
                    if (!bench.InnerBenchmarkLoop(innerParam))
                    {
                        Console.Error.WriteLine($"FATAL: Checksum verification failed during warmup in {name}");
                        return 1;
                    }
                }
            }

            double[] sampleUs = new double[samples];
            double freq = Stopwatch.Frequency;

            for (int s = 0; s < samples; s++)
            {
                long t0 = Stopwatch.GetTimestamp();
                for (int b = 0; b < batch; b++)
                {
                    if (!bench.InnerBenchmarkLoop(innerParam))
                    {
                        Console.Error.WriteLine($"FATAL: Checksum verification failed in {name}");
                        return 1;
                    }
                }
                long t1 = Stopwatch.GetTimestamp();
                double elapsedNs = (t1 - t0) * 1_000_000_000.0 / freq;
                double usPerIter = (elapsedNs / 1000.0) / batch;
                sampleUs[s] = usPerIter;
                Console.WriteLine($"SAMPLE_US={usPerIter.ToString("F4", CultureInfo.InvariantCulture)}");
            }

            double[] sorted = new double[samples];
            Array.Copy(sampleUs, sorted, samples);
            Array.Sort(sorted);
            int mid = sorted.Length / 2;
            double medianUs = (sorted.Length % 2 == 1)
                ? sorted[mid]
                : 0.5 * (sorted[mid - 1] + sorted[mid]);

            Console.WriteLine(
                $"RESULT benchmark={name} samples={samples} batch={batch} inner={innerParam} " +
                $"median_us={medianUs.ToString("F4", CultureInfo.InvariantCulture)} verified=true");
            return 0;
        }
    }
}
