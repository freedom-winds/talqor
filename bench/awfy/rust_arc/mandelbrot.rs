mod harness;

use harness::Benchmark;
use std::process::ExitCode;

struct Mandelbrot;

impl Mandelbrot {
    fn verify(result: i32, inner_iterations: i32) -> bool {
        if inner_iterations == 500 {
            return result == 191;
        }
        if inner_iterations == 750 {
            return result == 50;
        }
        if inner_iterations == 1 {
            return result == 128;
        }
        println!("No verification result for {} found", inner_iterations);
        println!("Result is: {}", result);
        false
    }

    fn mandelbrot(size: i32) -> i32 {
        let mut sum: i32 = 0;
        let mut byte_acc: i32 = 0;
        let mut bit_num: i32 = 0;

        let mut y: i32 = 0;
        while y < size {
            let ci = (2.0 * (y as f64) / (size as f64)) - 1.0;
            let mut x: i32 = 0;

            while x < size {
                let mut zr;
                let mut zrzr = 0.0_f64;
                let mut zi = 0.0_f64;
                let mut zizi = 0.0_f64;
                let cr = (2.0 * (x as f64) / (size as f64)) - 1.5;

                let mut z = 0;
                let mut not_done = true;
                let mut escape = 0;
                while not_done && z < 50 {
                    zr = zrzr - zizi + cr;
                    zi = (2.0 * zr * zi) + ci;

                    zrzr = zr * zr;
                    zizi = zi * zi;

                    if zrzr + zizi > 4.0 {
                        not_done = false;
                        escape = 1;
                    }
                    z += 1;
                }

                byte_acc = (byte_acc << 1) + escape;
                bit_num += 1;

                if bit_num == 8 {
                    sum ^= byte_acc;
                    byte_acc = 0;
                    bit_num = 0;
                } else if x == size - 1 {
                    byte_acc <<= 8 - bit_num;
                    sum ^= byte_acc;
                    byte_acc = 0;
                    bit_num = 0;
                }
                x += 1;
            }
            y += 1;
        }
        sum
    }
}

impl Benchmark for Mandelbrot {
    type Output = ();

    fn benchmark(&mut self) {}
    fn verify_result(&self, _: ()) -> bool {
        false
    }

    fn inner_benchmark_loop(&mut self, inner_iterations: i32) -> bool {
        Self::verify(Self::mandelbrot(inner_iterations), inner_iterations)
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Mandelbrot", Mandelbrot, 9, 1, 1, 500)
}
