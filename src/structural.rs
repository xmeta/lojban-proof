//! First-order Nat and List Nat folds. See docs/structural-fold.md.
use crate::inductive::{signature, Argument, Constructor, Field};
use crate::shared_ir;
use crate::{MAX_NODES, MAX_STEPS};

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Family {
    Nat,
    List,
}
#[derive(Debug, Copy, Clone)]
pub enum Op {
    Literal(u64),
    Parameter,
    Scrutinee,
    Field(usize),
    Alias(usize),
    Add(usize, usize),
    Mul(usize, usize),
    Recur(usize),
}
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Malformed,
    NonStructural,
    Limit,
    Kernel(shared_ir::Error),
}
type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Copy, Clone)]
enum Instruction {
    Literal(u64),
    Parameter,
    Current,
    Predecessor,
    Head,
    Alias(usize),
    Add(usize, usize),
    Mul(usize, usize),
    Hypothesis,
}
#[derive(Clone, Copy)]
struct Info {
    scalar: bool,
    child: bool,
}

/// A checked pair of branches. Code cannot be modified after compilation.
#[derive(Debug)]
pub struct Fold {
    family: Family,
    base: Vec<Instruction>,
    step: Vec<Instruction>,
}

fn compile(family: Family, step: bool, ops: &[Op]) -> Result<Vec<Instruction>> {
    use Instruction as I;
    if ops.len() > MAX_NODES {
        return Err(Error::Limit);
    }
    let mut info: Vec<Info> = vec![];
    let mut code = vec![];
    let scalar = Info {
        scalar: true,
        child: false,
    };
    let structural = Info {
        scalar: family == Family::Nat,
        child: false,
    };
    for op in ops {
        let get = |i: usize| info.get(i).copied().ok_or(Error::Malformed);
        let (instruction, origin) = match *op {
            Op::Literal(n) => (I::Literal(n), scalar),
            Op::Parameter => (I::Parameter, scalar),
            Op::Scrutinee => (I::Current, structural),
            Op::Field(i) if step => match (family, i) {
                (Family::Nat, 0) | (Family::List, 1) => (
                    I::Predecessor,
                    Info {
                        child: true,
                        ..structural
                    },
                ),
                (Family::List, 0) => (I::Head, scalar),
                _ => return Err(Error::Malformed),
            },
            Op::Field(_) => return Err(Error::Malformed),
            Op::Alias(i) => (I::Alias(i), get(i)?),
            Op::Add(a, b) | Op::Mul(a, b) => {
                if !get(a)?.scalar || !get(b)?.scalar {
                    return Err(Error::Malformed);
                }
                (
                    if matches!(op, Op::Add(..)) {
                        I::Add(a, b)
                    } else {
                        I::Mul(a, b)
                    },
                    scalar,
                )
            }
            Op::Recur(i) => {
                if !get(i)?.child {
                    return Err(Error::NonStructural);
                }
                (I::Hypothesis, scalar)
            }
        };
        info.push(origin);
        code.push(instruction);
    }
    if !info.last().is_some_and(|i| i.scalar) {
        return Err(Error::Malformed);
    }
    Ok(code)
}

impl Fold {
    pub fn check(family: Family, base: &[Op], step: &[Op]) -> Result<Self> {
        Ok(Self {
            family,
            base: compile(family, false, base)?,
            step: compile(family, true, step)?,
        })
    }

    pub fn nat(&self, n: usize, parameter: u64) -> Result<u64> {
        if self.family != Family::Nat {
            return Err(Error::Malformed);
        }
        Ok(self.run(n, &[], parameter)?[n])
    }
    pub fn list(&self, items: &[u64], parameter: u64) -> Result<u64> {
        if self.family != Family::List {
            return Err(Error::Malformed);
        }
        Ok(self.run(items.len(), items, parameter)?[items.len()])
    }

    fn run(&self, n: usize, items: &[u64], parameter: u64) -> Result<Vec<u64>> {
        use Argument::{Child, Local};
        use Field::{Parameter, Recursive};
        use Instruction as I;
        if n >= MAX_NODES || self.base.len() + n * self.step.len() > MAX_STEPS {
            return Err(Error::Limit);
        }
        let sig = match self.family {
            Family::Nat => signature(0, &[&[], &[Recursive]]),
            Family::List => signature(1, &[&[], &[Parameter(0), Recursive]]),
        }
        .map_err(|e| {
            if e == shared_ir::Error::Limit {
                Error::Limit
            } else {
                Error::Kernel(e)
            }
        })?;
        let mut terms = vec![Constructor {
            tag: 0,
            arguments: vec![],
        }];
        for i in 0..n {
            let arguments = match self.family {
                Family::Nat => vec![Child(i)],
                Family::List => vec![Local(n - 1 - i), Child(i)],
            };
            terms.push(Constructor { tag: 1, arguments });
        }
        let values = sig
            .values(&vec![0; items.len()], &terms)
            .map_err(Error::Kernel)?;
        let mut results: Vec<u64> = vec![];
        let mut registers: Vec<u64> = vec![];
        for i in 0..=n {
            let case = values.case(i).map_err(Error::Kernel)?;
            let code = if case.tag == 0 {
                &self.base
            } else {
                &self.step
            };
            registers.clear();
            for ins in code {
                // List handles are never observable as scalar values.
                let value = match *ins {
                    I::Literal(v) => v,
                    I::Parameter => parameter,
                    I::Current => i as u64,
                    I::Predecessor => case.calls[0] as u64,
                    I::Head => match case.arguments[0] {
                        Local(j) => items[j],
                        _ => return Err(Error::Malformed),
                    },
                    I::Hypothesis => results[case.calls[0]],
                    I::Alias(a) => registers[a],
                    I::Add(a, b) => registers[a].checked_add(registers[b]).ok_or(Error::Limit)?,
                    I::Mul(a, b) => registers[a].checked_mul(registers[b]).ok_or(Error::Limit)?,
                };
                registers.push(value);
            }
            results.push(*registers.last().ok_or(Error::Malformed)?);
        }
        Ok(results)
    }
}

/// List-valued primitive recursion with fixed nil and cons equations.
/// The scalar head expression has no access to the recursive result.
#[derive(Debug)]
pub struct ListMap(Fold);

impl ListMap {
    pub fn check(head: &[Op]) -> Result<Self> {
        if head.len() > MAX_NODES {
            return Err(Error::Limit);
        }
        for op in head {
            match op {
                Op::Field(0)
                | Op::Parameter
                | Op::Literal(_)
                | Op::Alias(_)
                | Op::Add(_, _)
                | Op::Mul(_, _) => {}
                Op::Recur(_) => return Err(Error::NonStructural),
                _ => return Err(Error::Malformed),
            }
        }
        Ok(Self(Fold::check(Family::List, &[Op::Literal(0)], head)?))
    }

    pub fn apply(&self, items: &[u64], parameter: u64) -> Result<Vec<u64>> {
        // Index zero is the empty tail. Each further entry is the mapped
        // head of the next larger suffix. Reverse once to realize cons.
        let mut heads = self.0.run(items.len(), items, parameter)?;
        heads.reverse();
        heads.pop();
        Ok(heads)
    }
}
