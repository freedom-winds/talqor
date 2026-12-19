pub struct Random {
    seed: i32,
}

impl Random {
    pub fn new() -> Self {
        Self { seed: 74755 }
    }

    pub fn next(&mut self) -> i32 {
        self.seed = self.seed.wrapping_mul(1309).wrapping_add(13849) & 65535;
        self.seed
    }
}
