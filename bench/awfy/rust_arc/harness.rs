use std::env;
use std::hint::black_box;
use std::process::ExitCode;
use std::time::Instant;

pub trait Benchmark {
    type Output;

    fn benchmark(&mut self) -> Self::Output;
    fn verify_result(&self, result: Self::Output) -> bool;

    fn inner_benchmark_loop(&mut self, inner_iterations: i32) -> bool {
        for _ in 0..inner_iterations {
            let result = self.benchmark();
            if !self.verify_result(result) {
                return false;
            }
        }
        true
    }
}

#[inline(never)]
fn run_iter<B: Benchmark>(bench: &mut B, inner_param: i32) -> bool {
    bench.inner_benchmark_loop(black_box(inner_param))
}

pub fn run_benchmark<B: Benchmark>(
    name: &str,
    mut bench: B,
    default_samples: i32,
    default_warmup: i32,
    default_batch: i32,
    default_inner_param: i32,
) -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let parse_arg = |idx: usize, default: i32| -> Option<i32> {
        match args.get(idx) {
            Some(s) => s.parse::<i32>().ok(),
            None => Some(default),
        }
    };

    let (Some(samples), Some(warmup), Some(batch), Some(inner_param)) = (
        parse_arg(1, default_samples),
        parse_arg(2, default_warmup),
        parse_arg(3, default_batch),
        parse_arg(4, default_inner_param),
    ) else {
        eprintln!("Invalid AWFY CLI parameters for {}", name);
        return ExitCode::from(2);
    };

    if samples < 1 || warmup < 0 || batch < 1 || inner_param < 1 {
        eprintln!("Invalid AWFY CLI parameters for {}", name);
        return ExitCode::from(2);
    }

    for _ in 0..warmup {
        for _ in 0..batch {
            if !run_iter(&mut bench, inner_param) {
                eprintln!("FATAL: Checksum verification failed during warmup in {}", name);
                return ExitCode::from(1);
            }
        }
    }

    let mut sample_us = Vec::with_capacity(samples as usize);
    for _ in 0..samples {
        let t0 = Instant::now();
        for _ in 0..batch {
            if !run_iter(&mut bench, inner_param) {
                eprintln!("FATAL: Checksum verification failed in {}", name);
                return ExitCode::from(1);
            }
        }
        let elapsed_ns = t0.elapsed().as_nanos() as f64;
        let us_per_iter = (elapsed_ns / 1000.0) / (batch as f64);
        sample_us.push(us_per_iter);
        println!("SAMPLE_US={:.4}", us_per_iter);
    }

    let mut sorted = sample_us;
    sorted.sort_by(|a, b| a.total_cmp(b));
    let mid = sorted.len() / 2;
    let median_us = if sorted.len() % 2 == 1 {
        sorted[mid]
    } else {
        0.5 * (sorted[mid - 1] + sorted[mid])
    };

    println!(
        "RESULT benchmark={} samples={} batch={} inner={} median_us={:.4} verified=true",
        name, samples, batch, inner_param, median_us
    );
    ExitCode::SUCCESS
}
