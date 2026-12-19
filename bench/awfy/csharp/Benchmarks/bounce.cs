using System;
using Awfy.Som;

namespace Awfy.Benchmarks
{
    public sealed class Bounce : IBenchmark
    {
        private struct Ball
        {
            private int _x;
            private int _y;
            private int _xVel;
            private int _yVel;

            public Ball(Som.Random random)
            {
                _x = random.Next() % 500;
                _y = random.Next() % 500;
                _xVel = (random.Next() % 300) - 150;
                _yVel = (random.Next() % 300) - 150;
            }

            public bool DoBounce()
            {
                const int xLimit = 500;
                const int yLimit = 500;
                bool bounced = false;

                _x += _xVel;
                _y += _yVel;
                if (_x > xLimit)
                {
                    _x = xLimit;
                    _xVel = -Math.Abs(_xVel);
                    bounced = true;
                }
                if (_x < 0)
                {
                    _x = 0;
                    _xVel = Math.Abs(_xVel);
                    bounced = true;
                }
                if (_y > yLimit)
                {
                    _y = yLimit;
                    _yVel = -Math.Abs(_yVel);
                    bounced = true;
                }
                if (_y < 0)
                {
                    _y = 0;
                    _yVel = Math.Abs(_yVel);
                    bounced = true;
                }
                return bounced;
            }
        }

        private static int Benchmark()
        {
            Som.Random random = new Som.Random();
            const int ballCount = 100;
            int bounces = 0;
            Ball[] balls = new Ball[ballCount];

            for (int i = 0; i < ballCount; i++)
            {
                balls[i] = new Ball(random);
            }
            for (int j = 0; j < 50; j++)
            {
                for (int i = 0; i < ballCount; i++)
                {
                    if (balls[i].DoBounce())
                    {
                        bounces++;
                    }
                }
            }
            return bounces;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (Benchmark() != 1331)
                {
                    return false;
                }
            }
            return true;
        }
    }
}
