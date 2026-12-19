using System;

namespace Awfy.Benchmarks
{
    public sealed class Towers : IBenchmark
    {
        private sealed class TowersDisk
        {
            public readonly int Size;
            public TowersDisk Next;

            public TowersDisk(int size)
            {
                Size = size;
            }
        }

        private TowersDisk[] _piles;
        private int _movesDone;

        private void PushDisk(TowersDisk disk, int pile)
        {
            TowersDisk top = _piles[pile];
            if (top != null && disk.Size >= top.Size)
            {
                Console.Error.Write("Cannot put a big disk on a smaller one");
                Environment.Exit(1);
            }
            disk.Next = top;
            _piles[pile] = disk;
        }

        private TowersDisk PopDiskFrom(int pile)
        {
            TowersDisk top = _piles[pile];
            if (top == null)
            {
                Console.Error.Write("Attempting to remove a disk from an empty pile");
                Environment.Exit(1);
            }
            _piles[pile] = top.Next;
            top.Next = null;
            return top;
        }

        private void MoveTopDisk(int fromPile, int toPile)
        {
            PushDisk(PopDiskFrom(fromPile), toPile);
            _movesDone++;
        }

        private void BuildTowerAt(int pile, int disks)
        {
            for (int i = disks; i >= 0; i--)
            {
                PushDisk(new TowersDisk(i), pile);
            }
        }

        private void MoveDisks(int disks, int fromPile, int toPile)
        {
            if (disks == 1)
            {
                MoveTopDisk(fromPile, toPile);
            }
            else
            {
                int otherPile = (3 - fromPile) - toPile;
                MoveDisks(disks - 1, fromPile, otherPile);
                MoveTopDisk(fromPile, toPile);
                MoveDisks(disks - 1, otherPile, toPile);
            }
        }

        private int Benchmark()
        {
            _piles = new TowersDisk[3];
            BuildTowerAt(0, 13);
            _movesDone = 0;
            MoveDisks(13, 0, 1);
            return _movesDone;
        }

        public bool InnerBenchmarkLoop(int innerIterations)
        {
            for (int i = 0; i < innerIterations; i++)
            {
                if (Benchmark() != 8191)
                {
                    return false;
                }
            }
            return true;
        }
    }
}
