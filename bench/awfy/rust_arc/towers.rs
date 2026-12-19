mod harness;

use harness::Benchmark;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::Rc;

type DiskRef = Rc<RefCell<TowersDisk>>;

struct TowersDisk {
    size: i32,
    next: Option<DiskRef>,
}

struct Towers {
    piles: [Option<DiskRef>; 3],
    moves_done: i32,
}

impl Towers {
    fn new() -> Self {
        Self {
            piles: [None, None, None],
            moves_done: 0,
        }
    }

    fn push_disk(&mut self, disk: DiskRef, pile: usize) {
        if let Some(top) = self.piles[pile].as_ref() {
            if disk.borrow().size >= top.borrow().size {
                eprintln!("Cannot put a big disk on a smaller one");
                std::process::exit(1);
            }
        }
        disk.borrow_mut().next = self.piles[pile].take();
        self.piles[pile] = Some(disk);
    }

    fn pop_disk_from(&mut self, pile: usize) -> DiskRef {
        let top = match self.piles[pile].take() {
            Some(disk) => disk,
            None => {
                eprintln!("Attempting to remove a disk from an empty pile");
                std::process::exit(1);
            }
        };
        let next = top.borrow_mut().next.take();
        self.piles[pile] = next;
        top
    }

    fn move_top_disk(&mut self, from_pile: usize, to_pile: usize) {
        let disk = self.pop_disk_from(from_pile);
        self.push_disk(disk, to_pile);
        self.moves_done += 1;
    }

    fn build_tower_at(&mut self, pile: usize, disks: i32) {
        for i in (0..=disks).rev() {
            let disk = Rc::new(RefCell::new(TowersDisk {
                size: i,
                next: None,
            }));
            self.push_disk(disk, pile);
        }
    }

    fn move_disks(&mut self, disks: i32, from_pile: usize, to_pile: usize) {
        if disks == 1 {
            self.move_top_disk(from_pile, to_pile);
        } else {
            let other_pile = 3 - from_pile - to_pile;
            self.move_disks(disks - 1, from_pile, other_pile);
            self.move_top_disk(from_pile, to_pile);
            self.move_disks(disks - 1, other_pile, to_pile);
        }
    }
}

impl Benchmark for Towers {
    type Output = i32;

    fn benchmark(&mut self) -> i32 {
        self.piles = [None, None, None];
        self.build_tower_at(0, 13);
        self.moves_done = 0;
        self.move_disks(13, 0, 1);
        self.piles = [None, None, None];
        self.moves_done
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 8191
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Towers", Towers::new(), 9, 1, 50, 1)
}
