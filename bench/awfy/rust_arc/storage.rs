mod harness;
mod random;

use harness::Benchmark;
use random::Random;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::Rc;

type TreeNodeRef = Rc<RefCell<ArrayTree>>;
type TreeArrayRef = Rc<RefCell<Vec<TreeNodeRef>>>;

struct ArrayTree {
    _children: Option<TreeArrayRef>,
}

struct Storage {
    count: i32,
}

impl Storage {
    fn new() -> Self {
        Self { count: 0 }
    }

    fn build_tree_depth(&mut self, depth: i32, rng: &mut Random) -> TreeArrayRef {
        self.count += 1;
        if depth == 1 {
            let len = ((rng.next() % 10) + 1) as usize;
            let mut v = Vec::with_capacity(len);
            for _ in 0..len {
                v.push(Rc::new(RefCell::new(ArrayTree { _children: None })));
            }
            return Rc::new(RefCell::new(v));
        }

        let mut v = Vec::with_capacity(4);
        for _ in 0..4 {
            let children = self.build_tree_depth(depth - 1, rng);
            v.push(Rc::new(RefCell::new(ArrayTree {
                _children: Some(children),
            })));
        }
        Rc::new(RefCell::new(v))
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
