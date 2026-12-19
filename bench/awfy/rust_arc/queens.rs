mod harness;

use harness::Benchmark;
use std::process::ExitCode;

struct Queens {
    free_maxs: Box<[bool; 16]>,
    free_rows: Box<[bool; 8]>,
    free_mins: Box<[bool; 16]>,
    queen_rows: Box<[i32; 8]>,
}

impl Queens {
    fn new() -> Self {
        Self {
            free_maxs: Box::new([true; 16]),
            free_rows: Box::new([true; 8]),
            free_mins: Box::new([true; 16]),
            queen_rows: Box::new([-1; 8]),
        }
    }

    fn queens(&mut self) -> bool {
        self.free_rows = Box::new([true; 8]);
        self.free_maxs = Box::new([true; 16]);
        self.free_mins = Box::new([true; 16]);
        self.queen_rows = Box::new([-1; 8]);
        self.place_queen(0)
    }

    fn place_queen(&mut self, c: usize) -> bool {
        for r in 0..8 {
            if self.get_row_column(r, c) {
                self.queen_rows[r] = c as i32;
                self.set_row_column(r, c, false);

                if c == 7 {
                    return true;
                }
                if self.place_queen(c + 1) {
                    return true;
                }
                self.set_row_column(r, c, true);
            }
        }
        false
    }

    fn get_row_column(&self, r: usize, c: usize) -> bool {
        self.free_rows[r] && self.free_maxs[c + r] && self.free_mins[c + 7 - r]
    }

    fn set_row_column(&mut self, r: usize, c: usize, v: bool) {
        self.free_rows[r] = v;
        self.free_maxs[c + r] = v;
        self.free_mins[c + 7 - r] = v;
    }
}

impl Benchmark for Queens {
    type Output = bool;

    fn benchmark(&mut self) -> bool {
        let mut result = true;
        for _ in 0..10 {
            result = result && self.queens();
        }
        result
    }

    fn verify_result(&self, result: bool) -> bool {
        result
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Queens", Queens::new(), 9, 1, 160, 1)
}
