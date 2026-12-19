mod harness;

use harness::Benchmark;
use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::Rc;

type ElemRef = Rc<RefCell<Element>>;

struct Element {
    _val: i32,
    next: Option<ElemRef>,
}

impl Element {
    fn length(node: &ElemRef) -> i32 {
        let next = node.borrow().next.clone();
        match next {
            None => 1,
            Some(n) => 1 + Self::length(&n),
        }
    }
}

struct List;

impl List {
    fn make_list(length: i32) -> Option<ElemRef> {
        if length == 0 {
            return None;
        }
        let next = Self::make_list(length - 1);
        Some(Rc::new(RefCell::new(Element { _val: length, next })))
    }

    fn is_shorter_than(mut x: Option<ElemRef>, mut y: Option<ElemRef>) -> bool {
        while let Some(y_node) = y {
            match x {
                None => return true,
                Some(x_node) => {
                    x = x_node.borrow().next.clone();
                    y = y_node.borrow().next.clone();
                }
            }
        }
        false
    }

    fn tail(x: Option<ElemRef>, y: Option<ElemRef>, z: Option<ElemRef>) -> Option<ElemRef> {
        if Self::is_shorter_than(y.clone(), x.clone()) {
            let x_next = x.as_ref().and_then(|n| n.borrow().next.clone());
            let y_next = y.as_ref().and_then(|n| n.borrow().next.clone());
            let z_next = z.as_ref().and_then(|n| n.borrow().next.clone());
            Self::tail(
                Self::tail(x_next, y.clone(), z.clone()),
                Self::tail(y_next, z.clone(), x.clone()),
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
        let result = Self::tail(x, y, z);
        result.map_or(0, |node| Element::length(&node))
    }

    fn verify_result(&self, result: i32) -> bool {
        result == 10
    }
}

// === AWFY HARNESS ===
fn main() -> ExitCode {
    harness::run_benchmark("List", List, 9, 1, 300, 1)
}
