mod harness;

use harness::Benchmark;
use std::process::ExitCode;

struct Permute {
    count: i32,
    v: Box<[i32; 6]>,
}

impl Permute {
    fn new() -> Self {
        Self {
            count: 0,
            v: Box::new([0; 6]),
        }
    }

    fn permute(&mut self, n: usize) {
        self.count += 1;
        if n != 0 {
            let n1 = n - 1;
            self.permute(n1);
            let mut i = n1 as i32;
            while i >= 0 {
                let ui = i as usize;
                self.v.swap(n1, ui);
                self.permute(n1);
                self.v.swap(n1, ui);
                i -= 1;
            }
        }
    }
}

impl Benchmark for Permute {
    type Output = i32;

    fn benchmark(&mut self) -> i32 {
        self.count = 0;
        self.v = Box::new([0; 6]);
        self.permute(6);
        self.count
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 8660
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Permute", Permute::new(), 9, 1, 100, 1)
}
