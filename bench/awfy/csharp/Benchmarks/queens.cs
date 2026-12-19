using System;

namespace Awfy.Benchmarks
{
    public sealed class Queens : IBenchmark
    {
        private bool[] _freeMaxs;
        private bool[] _freeRows;
        private bool[] _freeMins;
        private int[] _queenRows;

        private bool RunQueens()
        {
            _freeRows = new bool[8];
            Array.Fill(_freeRows, true);
            _freeMaxs = new bool[16];
            Array.Fill(_freeMaxs, true);
            _freeMins = new bool[16];
            Array.Fill(_freeMins, true);
            _queenRows = new int[8];
            Array.Fill(_queenRows, -1);

            return PlaceQueen(0);
        }

        private bool PlaceQueen(int c)
        {
            for (int r = 0; r < 8; r++)
            {
                if (GetRowColumn(r, c))
                {
                    _queenRows[r] = c;
                    SetRowColumn(r, c, false);

                    if (c == 7)
                    {
                        return true;
                    }

                    if (PlaceQueen(c + 1))
                    {
                        return true;
                    }
                    SetRowColumn(r, c, true);
                }
            }
            return false;
        }

        private bool GetRowColumn(int r, int c)
        {
            return _freeRows[r] && _freeMaxs[c + r] && _freeMins[c - r + 7];
        }

        private void SetRowColumn(int r, int c, bool v)
        {
            _freeRows[r] = v;
            _freeMaxs[c + r] = v;
            _freeMins[c - r + 7] = v;
        }

        private bool Benchmark()
        {
            bool result = true;
            for (int i = 0; i < 10; i++)
            {
                result = result && RunQueens();
            }
            return result;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (!Benchmark())
                {
                    return false;
                }
            }
            return true;
        }
    }
}
