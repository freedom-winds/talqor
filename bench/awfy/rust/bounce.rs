mod harness;
mod random;

use harness::Benchmark;
use random::Random;
use std::process::ExitCode;

#[derive(Clone, Copy)]
struct Ball {
    x: i32,
    y: i32,
    x_vel: i32,
    y_vel: i32,
}

impl Ball {
    fn from_random(rng: &mut Random) -> Self {
        Self {
            x: rng.next() % 500,
            y: rng.next() % 500,
            x_vel: (rng.next() % 300) - 150,
            y_vel: (rng.next() % 300) - 150,
        }
    }

    fn bounce(&mut self) -> bool {
        const X_LIMIT: i32 = 500;
        const Y_LIMIT: i32 = 500;
        let mut bounced = false;

        self.x += self.x_vel;
        self.y += self.y_vel;
        if self.x > X_LIMIT {
            self.x = X_LIMIT;
            self.x_vel = -self.x_vel.abs();
            bounced = true;
        }
        if self.x < 0 {
            self.x = 0;
            self.x_vel = self.x_vel.abs();
            bounced = true;
        }
        if self.y > Y_LIMIT {
            self.y = Y_LIMIT;
            self.y_vel = -self.y_vel.abs();
            bounced = true;
        }
        if self.y < 0 {
            self.y = 0;
            self.y_vel = self.y_vel.abs();
            bounced = true;
        }
        bounced
    }
}

struct Bounce;

impl Benchmark for Bounce {
    type Output = i32;

    fn benchmark(&mut self) -> i32 {
        let mut rng = Random::new();
        let mut bounces = 0;
        let mut balls = [Ball {
            x: 0,
            y: 0,
            x_vel: 0,
            y_vel: 0,
        }; 100];

        for ball in &mut balls {
            *ball = Ball::from_random(&mut rng);
        }

        for _ in 0..50 {
            for ball in &mut balls {
                if ball.bounce() {
                    bounces += 1;
                }
            }
        }
        bounces
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 1331
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("Bounce", Bounce, 9, 1, 500, 1)
}
