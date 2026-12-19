using System;

namespace Awfy.Benchmarks
{
    public sealed class NBody : IBenchmark
    {
        private sealed class Body
        {
            private const double Pi = 3.141592653589793;
            private const double SolarMass = 4.0 * Pi * Pi;
            private const double DaysPerYear = 365.24;

            public double X;
            public double Y;
            public double Z;
            public double VX;
            public double VY;
            public double VZ;
            public double Mass;

            private Body(double x, double y, double z, double vx, double vy, double vz, double mass)
            {
                X = x;
                Y = y;
                Z = z;
                VX = vx * DaysPerYear;
                VY = vy * DaysPerYear;
                VZ = vz * DaysPerYear;
                Mass = mass * SolarMass;
            }

            public void OffsetMomentum(double px, double py, double pz)
            {
                VX = -(px / SolarMass);
                VY = -(py / SolarMass);
                VZ = -(pz / SolarMass);
            }

            public static Body Jupiter() => new Body(
                4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
                1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05,
                9.54791938424326609e-04);

            public static Body Saturn() => new Body(
                8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
                -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05,
                2.85885980666130812e-04);

            public static Body Uranus() => new Body(
                1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
                2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05,
                4.36624404335156298e-05);

            public static Body Neptune() => new Body(
                1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
                2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05,
                5.15138902046611451e-05);

            public static Body Sun() => new Body(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0);
        }

        private sealed class NBodySystem
        {
            private const int BodiesSize = 5;
            private readonly Body[] _bodies;

            public NBodySystem()
            {
                _bodies = new Body[BodiesSize]
                {
                    Body.Sun(),
                    Body.Jupiter(),
                    Body.Saturn(),
                    Body.Uranus(),
                    Body.Neptune(),
                };

                double px = 0.0;
                double py = 0.0;
                double pz = 0.0;
                for (int i = 0; i < BodiesSize; i++)
                {
                    px += _bodies[i].VX * _bodies[i].Mass;
                    py += _bodies[i].VY * _bodies[i].Mass;
                    pz += _bodies[i].VZ * _bodies[i].Mass;
                }
                _bodies[0].OffsetMomentum(px, py, pz);
            }

            public void Advance(double dt)
            {
                for (int i = 0; i < BodiesSize; i++)
                {
                    Body iBody = _bodies[i];
                    for (int j = i + 1; j < BodiesSize; j++)
                    {
                        Body jBody = _bodies[j];
                        double dx = iBody.X - jBody.X;
                        double dy = iBody.Y - jBody.Y;
                        double dz = iBody.Z - jBody.Z;

                        double dSquared = (dx * dx) + (dy * dy) + (dz * dz);
                        double distance = Math.Sqrt(dSquared);
                        double mag = dt / (dSquared * distance);

                        iBody.VX -= dx * jBody.Mass * mag;
                        iBody.VY -= dy * jBody.Mass * mag;
                        iBody.VZ -= dz * jBody.Mass * mag;

                        jBody.VX += dx * iBody.Mass * mag;
                        jBody.VY += dy * iBody.Mass * mag;
                        jBody.VZ += dz * iBody.Mass * mag;
                    }
                }

                for (int i = 0; i < BodiesSize; i++)
                {
                    Body b = _bodies[i];
                    b.X += dt * b.VX;
                    b.Y += dt * b.VY;
                    b.Z += dt * b.VZ;
                }
            }

            public double Energy()
            {
                double e = 0.0;
                for (int i = 0; i < BodiesSize; i++)
                {
                    Body iBody = _bodies[i];
                    e += 0.5 * iBody.Mass * ((iBody.VX * iBody.VX) + (iBody.VY * iBody.VY) + (iBody.VZ * iBody.VZ));
                    for (int j = i + 1; j < BodiesSize; j++)
                    {
                        Body jBody = _bodies[j];
                        double dx = iBody.X - jBody.X;
                        double dy = iBody.Y - jBody.Y;
                        double dz = iBody.Z - jBody.Z;
                        double distance = Math.Sqrt((dx * dx) + (dy * dy) + (dz * dz));
                        e -= (iBody.Mass * jBody.Mass) / distance;
                    }
                }
                return e;
            }
        }

        private static bool VerifyResult(double result, int innerIterations)
        {
            double expected;
            switch (innerIterations)
            {
                case 1: expected = -0.16907495402506745; break;
                case 1000: expected = -0.169087605234606; break;
                case 2500: expected = -0.16904494640912998; break;
                case 6000: expected = -0.16906451438666262; break;
                case 15000: expected = -0.169057006678299; break;
                case 40000: expected = -0.16905240492390325; break;
                case 100000: expected = -0.16907985939165887; break;
                case 250000: expected = -0.1690859889909308; break;
                case 600000: expected = -0.16909732952327347; break;
                case 1500000: expected = -0.1690571525383204; break;
                case 4000000: expected = -0.1690492626284344; break;
                case 10000000: expected = -0.1690778416543499; break;
                case 16000000: expected = -0.1690175726653723; break;
                default:
                    Console.WriteLine($"No verification result for {innerIterations} found");
                    Console.WriteLine($"Result is: {result}");
                    return false;
            }
            return Math.Abs(result - expected) < 1e-12;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            NBodySystem system = new NBodySystem();
            for (int i = 0; i < innerIterations; i++)
            {
                system.Advance(0.01);
            }
            return VerifyResult(system.Energy(), innerIterations);
        }
    }
}
