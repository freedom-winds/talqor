using System;
using Awfy.Benchmarks;

namespace Awfy
{
    public static class Program
    {
        // === AWFY HARNESS ===
        public static int Main(string[] args)
        {
            if (args.Length < 1)
            {
                Console.Error.WriteLine("Usage: Awfy <slug> [samples] [warmup] [batch] [inner_param]");
                return 2;
            }

            string slug = args[0].ToLowerInvariant();
            string[] rest = new string[args.Length - 1];
            Array.Copy(args, 1, rest, 0, rest.Length);

            switch (slug)
            {
                case "idle":
                    Console.WriteLine("IDLE_OK");
                    return 0;
                case "mandelbrot":
                    return Harness.RunBenchmark("Mandelbrot", () => new Mandelbrot(), rest, 9, 1, 1, 500);
                case "nbody":
                    return Harness.RunBenchmark("NBody", () => new NBody(), rest, 9, 1, 1, 100000);
                case "sieve":
                    return Harness.RunBenchmark("Sieve", () => new Sieve(), rest, 9, 1, 500, 1);
                case "permute":
                    return Harness.RunBenchmark("Permute", () => new Permute(), rest, 9, 1, 100, 1);
                case "queens":
                    return Harness.RunBenchmark("Queens", () => new Queens(), rest, 9, 1, 160, 1);
                case "towers":
                    return Harness.RunBenchmark("Towers", () => new Towers(), rest, 9, 1, 50, 1);
                case "bounce":
                    return Harness.RunBenchmark("Bounce", () => new Bounce(), rest, 9, 1, 500, 1);
                case "list":
                    return Harness.RunBenchmark("List", () => new ListBenchmark(), rest, 9, 1, 300, 1);
                case "storage":
                    return Harness.RunBenchmark("Storage", () => new Storage(), rest, 9, 1, 50, 1);
                case "json":
                    return Harness.RunBenchmark("Json", () => new Json(), rest, 9, 1, 20, 1);
                case "havlak":
                    return Harness.RunBenchmark("Havlak", () => new Havlak(), rest, 9, 1, 5, 1);
                case "cd":
                    return Harness.RunBenchmark("CD", () => new CD(), rest, 9, 1, 2, 100);
                case "richards":
                    return Harness.RunBenchmark("Richards", () => new Richards(), rest, 9, 1, 20, 1);
                case "deltablue":
                    return Harness.RunBenchmark("DeltaBlue", () => new DeltaBlue(), rest, 9, 1, 5, 1200);
                default:
                    Console.Error.WriteLine($"Unknown benchmark: {slug}");
                    return 2;
            }
        }
    }
}
