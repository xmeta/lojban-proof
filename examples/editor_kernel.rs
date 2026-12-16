//! Integer-only adapter for the offline editor, shared by Wasm and native tests.
#![deny(unsafe_op_in_unsafe_fn)]
use lojban_proof::{check, Error, Rule, Term, Type, MAX_NODES};

#[derive(Default)]
struct Input {
    types: Vec<Type>,
    terms: Vec<Term>,
    invalid: bool,
    limit: bool,
}

impl Input {
    fn push(&mut self, op: u32, a: u32, b: u32, c: u32) {
        if self.types.len() + self.terms.len() >= 2 * MAX_NODES {
            self.limit = true;
            return;
        }
        let ty = a as usize;
        let x = b as usize;
        let y = c as usize;
        match op {
            0 => self.types.push(Type::Atom(a)),
            1 => self.types.push(Type::Arrow(ty, x)),
            2 => self.terms.push(Term {
                ty,
                rule: Rule::Hyp(x),
            }),
            3 => self.terms.push(Term {
                ty,
                rule: Rule::Intro(x),
            }),
            4 => self.terms.push(Term {
                ty,
                rule: Rule::Apply(x, y),
            }),
            _ => self.invalid = true,
        }
    }

    #[cfg(target_arch = "wasm32")]
    fn finish_shared(self, goal: u32, root: u32) -> u32 {
        use lojban_proof::shared_ir::{lower_implication, Error as IrError};
        if self.limit {
            return 2;
        }
        if self.invalid {
            return 1;
        }
        let mut atoms: Vec<_> = self
            .types
            .iter()
            .filter_map(|ty| match ty {
                Type::Atom(a) => Some(*a),
                Type::Arrow(..) => None,
            })
            .collect();
        atoms.sort_unstable();
        atoms.dedup();
        // The adapter performs the legacy check before constructing a candidate.
        match lower_implication(
            &self.types,
            &self.terms,
            goal as usize,
            root as usize,
            &atoms,
        )
        .and_then(|proof| proof.check())
        {
            Ok(()) => 0,
            Err(IrError::Limit | IrError::Kernel(lojban_proof::dependent::Error::Limit)) => 2,
            Err(_) => 1,
        }
    }

    fn finish(self, goal: u32, root: u32) -> u32 {
        if self.limit {
            return 2;
        }
        if self.invalid {
            return 1;
        }
        match check(&self.types, &self.terms, goal as usize, root as usize) {
            Ok(()) => 0,
            Err(Error::Limit) => 2,
            Err(_) => 1,
        }
    }
}

#[cfg(target_arch = "wasm32")]
mod wasm {
    use super::*;
    use std::cell::RefCell;
    thread_local! { static STATE: RefCell<Input> = RefCell::default(); }

    #[no_mangle]
    pub extern "C" fn reset() {
        STATE.with(|s| {
            s.take();
        });
    }
    #[no_mangle]
    pub extern "C" fn push(op: u32, a: u32, b: u32, c: u32) {
        STATE.with(|s| s.borrow_mut().push(op, a, b, c));
    }
    #[no_mangle]
    pub extern "C" fn finish_shared(goal: u32, root: u32) -> u32 {
        STATE.with(|s| s.take().finish_shared(goal, root))
    }
    #[no_mangle]
    pub extern "C" fn finish(goal: u32, root: u32) -> u32 {
        STATE.with(|s| s.take().finish(goal, root))
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    use std::io::BufRead;
    let mut input = Input::default();
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<u32> = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        match fields.as_slice() {
            [op, a, b, c] => input.push(*op, *a, *b, *c),
            [goal, root] => println!("{}", std::mem::take(&mut input).finish(*goal, *root)),
            _ => panic!("invalid test fixture"),
        }
    }
}
