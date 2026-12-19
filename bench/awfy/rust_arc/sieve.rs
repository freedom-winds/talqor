mod harness;

use harness::Benchmark;
use std::process::ExitCode;

struct Sieve;

impl Sieve {
    fn sieve(flags: &mut [bool; 5000], size: usize) -> i32 {
        let mut prime_count = 0;
        let mut i = 2;
        while i <= size {
            if flags[i - 1] {
                prime_count += 1;
                let mut k = i + i;
                while k <= size {
                    flags[k - 1] = false;
                    k += i;
                }
            }
            i += 1;
        }
        prime_count
    }
}

impl Benchmark for Sieve {
    type Output = i32;

    fn benchmark(&mut self) -> i32 {
        let mut flags = [true; 5000];
        Self::sieve(&mut flags, 5000)
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 669
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Sieve", Sieve, 9, 1, 500, 1)
}
