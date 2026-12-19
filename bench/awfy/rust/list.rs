mod harness;

use harness::Benchmark;
use std::process::ExitCode;

struct Element {
    _val: i32,
    next: Option<Box<Element>>,
}

impl Element {
    fn length(&self) -> i32 {
        match self.next.as_deref() {
            None => 1,
            Some(next) => 1 + next.length(),
        }
    }
}

struct List;

impl List {
    fn make_list(length: i32) -> Option<Box<Element>> {
        if length == 0 {
            return None;
        }
        Some(Box::new(Element {
            _val: length,
            next: Self::make_list(length - 1),
        }))
    }

    fn is_shorter_than(mut x: Option<&Element>, mut y: Option<&Element>) -> bool {
        while let Some(y_node) = y {
            match x {
                None => return true,
                Some(x_node) => {
                    x = x_node.next.as_deref();
                    y = y_node.next.as_deref();
                }
            }
        }
        false
    }

    fn tail<'a>(
        x: Option<&'a Element>,
        y: Option<&'a Element>,
        z: Option<&'a Element>,
    ) -> Option<&'a Element> {
        if Self::is_shorter_than(y, x) {
            let x_next = x.and_then(|n| n.next.as_deref());
            let y_next = y.and_then(|n| n.next.as_deref());
            let z_next = z.and_then(|n| n.next.as_deref());
            Self::tail(
                Self::tail(x_next, y, z),
                Self::tail(y_next, z, x),
                Self::tail(z_next, x, y),
            )
        } else {
            z
        }
    }
}

impl Benchmark for List {
    type Output = i32;

    fn benchmark(&mut self) -> i32 {
        let x = Self::make_list(15);
        let y = Self::make_list(10);
        let z = Self::make_list(6);
        let result = Self::tail(x.as_deref(), y.as_deref(), z.as_deref());
        result.map_or(0, Element::length)
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 10
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("List", List, 9, 1, 300, 1)
}
