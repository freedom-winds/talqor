mod harness;
mod random;

use harness::Benchmark;
use random::Random;
use std::process::ExitCode;

struct ArrayTree {
    _children: Option<Box<[ArrayTree]>>,
}

struct Storage {
    count: i32,
}

impl Storage {
    fn new() -> Self {
        Self { count: 0 }
    }

    fn build_tree_depth(&mut self, depth: i32, rng: &mut Random) -> Option<Box<[ArrayTree]>> {
        self.count += 1;
        if depth == 1 {
            let len = ((rng.next() % 10) + 1) as usize;
            let mut v = Vec::with_capacity(len);
            for _ in 0..len {
                v.push(ArrayTree { _children: None });
            }
            return Some(v.into_boxed_slice());
        }

        let mut v = Vec::with_capacity(4);
        for _ in 0..4 {
            let _children = self.build_tree_depth(depth - 1, rng);
            v.push(ArrayTree { _children });
        }
        Some(v.into_boxed_slice())
    }
}

impl Benchmark for Storage {
    type Output = i32;

    fn benchmark(&mut self) -> i32 {
        let mut rng = Random::new();
        self.count = 0;
        let _tree = self.build_tree_depth(7, &mut rng);
        self.count
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 5461
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Storage", Storage::new(), 9, 1, 50, 1)
}
