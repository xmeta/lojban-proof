//! Lean rendering and a bounded proof candidate for the shared Pi fragment.
use crate::ast::{error, Kind, Result};
use crate::ir::*;
use lojban_proof::shared_ir::{Arena, Definition, Error, Expr, Id};
use std::fmt::Write;

fn limit() -> crate::ast::Diagnostic {
    error(Kind::Limit, 0..0, "proof/render resource limit")
}
fn bad() -> crate::ast::Diagnostic {
    error(Kind::Type, 0..0, "invalid statement selection or IR")
}

pub fn render(f: &F) -> Result<String> {
    fn go(f: &F, out: &mut String, depth: usize, fuel: &mut usize) -> Result<()> {
        if depth >= MAX_DEPTH || *fuel == 0 || out.len() > 65536 {
            return Err(limit());
        }
        *fuel -= 1;
        match f.as_ref() {
            Formula::Atom(a) => {
                write!(out, "({}", a.predicate.lean()).unwrap();
                for s in &a.arguments {
                    write!(out, " {}", s.lean()).unwrap();
                }
                out.push(')');
            }
            Formula::Arrow(a, b) => {
                out.push('(');
                go(a, out, depth + 1, fuel)?;
                out.push_str(" -> ");
                go(b, out, depth + 1, fuel)?;
                out.push(')');
            }
            Formula::Quant(q, b, f) => {
                match q {
                    Quantifier::All => write!(out, "(∀ (b{} : {}), ", b.id, b.ty.lean()).unwrap(),
                    Quantifier::Exists => {
                        write!(out, "(Exists (fun (b{} : {}) => ", b.id, b.ty.lean()).unwrap()
                    }
                }
                go(f, out, depth + 1, fuel)?;
                out.push(')');
                if *q == Quantifier::Exists {
                    out.push(')');
                }
            }
        }
        if out.len() > 65536 {
            return Err(limit());
        }
        Ok(())
    }
    let mut out = String::new();
    go(f, &mut out, 0, &mut 100000)?;
    Ok(out)
}

// This is only a candidate. Lean verification is performed by the pinned runner.
pub fn lean_candidate(doc: &Document, index: usize) -> Result<String> {
    let f = &doc.statements.get(index).ok_or_else(bad)?.formula;
    let env = &doc.revision.environment;
    let mut out=String::from("set_option warningAsError true\nset_option linter.unusedVariables false\nset_option maxHeartbeats 100000\ntheorem flpTheorem");
    for d in env.domains() {
        write!(out, " ({} : Type)", d.lean()).unwrap();
    }
    let params = env.parameters();
    for (i, (_, t)) in params.iter().enumerate() {
        write!(out, " (p{i} : {})", t.lean()).unwrap();
    }
    writeln!(out, " : {} := by", render(f)?).unwrap();
    let mut individuals: Vec<(String, Domain)> = params
        .iter()
        .enumerate()
        .filter_map(|(i, (_, t))| match t {
            Ty::Individual(d) => Some((format!("p{i}"), *d)),
            _ => None,
        })
        .collect();
    let mut goal = f.clone();
    let mut hypotheses: Vec<(usize, F)> = Vec::new();
    let mut n = 0;
    loop {
        if n >= MAX_DEPTH {
            return Err(limit());
        }
        let mut matched = None;
        for (i, h) in hypotheses.iter().rev() {
            if alpha_equal(h, &goal)? {
                matched = Some(*i);
                break;
            }
        }
        if let Some(i) = matched {
            writeln!(out, "  exact h{i}").unwrap();
            break;
        }
        match goal.as_ref() {
            Formula::Arrow(a, b) => {
                writeln!(out, "  intro h{n}").unwrap();
                // Keep identity proofs direct. Otherwise eliminate a single
                // explicit existential premise; Lean checks the destructuring
                // and all subsequent uses of the witness.
                if let Formula::Quant(Quantifier::Exists, binder, _) = a.as_ref() {
                    if !alpha_equal(a, b)? {
                        writeln!(out, "  obtain ⟨w{n}, e{n}⟩ := h{n}").unwrap();
                        if let Ty::Individual(d) = binder.ty {
                            individuals.push((format!("w{n}"), d));
                        }
                    } else {
                        hypotheses.push((n, a.clone()));
                    }
                } else {
                    hypotheses.push((n, a.clone()));
                }
                goal = b.clone();
            }
            Formula::Quant(Quantifier::All, b, f) => {
                writeln!(out, "  intro b{}", b.id).unwrap();
                if let Ty::Individual(d) = b.ty {
                    individuals.push((format!("b{}", b.id), d));
                }
                goal = f.clone();
            }
            Formula::Quant(Quantifier::Exists, b, f) => {
                let witness = match &b.ty {
                    Ty::Individual(d) => individuals
                        .iter()
                        .rev()
                        .find(|(_, x)| x == d)
                        .map(|(s, _)| s.clone()),
                    Ty::Predicate(ds) => Some(format!(
                        "(fun {} => True)",
                        ds.iter()
                            .map(|d| format!("(_ : {})", d.lean()))
                            .collect::<Vec<_>>()
                            .join(" ")
                    )),
                };
                let Some(w) = witness else {
                    out.push_str("  assumption\n");
                    break;
                };
                writeln!(out, "  refine ⟨{w}, ?_⟩").unwrap();
                goal = f.clone();
            }
            Formula::Atom(_) => {
                out.push_str("  first | assumption | solve_by_elim | exact True.intro\n");
                break;
            }
        }
        n += 1;
    }
    out.push_str("#print axioms flpTheorem\n");
    Ok(out)
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Verified,
    NotFound,
    Unsupported,
    Limit,
    Rejected,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Domain(Domain),
    Sym(Symbol),
    Hyp(usize),
    Anonymous,
}
struct Lower {
    arena: Arena,
    scope: Vec<Slot>,
}
type R<T> = std::result::Result<T, Verdict>;
impl Lower {
    fn add(&mut self, e: Expr) -> R<Id> {
        self.arena.push(e).map_err(ir_error)
    }
    fn var(&mut self, s: Slot) -> R<Id> {
        let n = self
            .scope
            .iter()
            .rev()
            .position(|x| *x == s)
            .ok_or(Verdict::Rejected)?;
        self.add(Expr::Var(n))
    }
    fn ty(&mut self, t: &Ty) -> R<Id> {
        match t {
            Ty::Individual(d) => self.var(Slot::Domain(*d)),
            Ty::Predicate(ds) => self.pred(ds),
        }
    }
    fn pred(&mut self, ds: &[Domain]) -> R<Id> {
        if let Some((d, rest)) = ds.split_first() {
            let a = self.var(Slot::Domain(*d))?;
            self.scope.push(Slot::Anonymous);
            let b = self.pred(rest)?;
            self.scope.pop();
            self.add(Expr::Pi(a, b))
        } else {
            self.add(Expr::Sort(0))
        }
    }
    fn formula(&mut self, f: &F, depth: usize) -> R<Id> {
        if depth >= MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        match f.as_ref() {
            Formula::Atom(a) => {
                let mut p = self.var(Slot::Sym(a.predicate))?;
                for s in &a.arguments {
                    let x = self.var(Slot::Sym(*s))?;
                    p = self.add(Expr::App(p, x))?;
                }
                Ok(p)
            }
            Formula::Arrow(a, b) => {
                let a = self.formula(a, depth + 1)?;
                self.scope.push(Slot::Anonymous);
                let b = self.formula(b, depth + 1)?;
                self.scope.pop();
                self.add(Expr::Pi(a, b))
            }
            Formula::Quant(Quantifier::All, b, f) => {
                let a = self.ty(&b.ty)?;
                self.scope.push(Slot::Sym(Symbol::Bound(b.id)));
                let b = self.formula(f, depth + 1)?;
                self.scope.pop();
                self.add(Expr::Pi(a, b))
            }
            Formula::Quant(Quantifier::Exists, _, _) => Err(Verdict::Unsupported),
        }
    }
    fn prove(&mut self, f: &F, hs: &mut Vec<F>, depth: usize) -> R<Id> {
        if depth >= MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        for (i, h) in hs.iter().enumerate().rev() {
            if alpha_equal(h, f).map_err(|_| Verdict::Limit)? {
                return self.var(Slot::Hyp(i));
            }
        }
        match f.as_ref() {
            Formula::Arrow(a, b) => {
                let t = self.formula(a, depth + 1)?;
                self.scope.push(Slot::Hyp(hs.len()));
                hs.push(a.clone());
                let body = self.prove(b, hs, depth + 1)?;
                hs.pop();
                self.scope.pop();
                self.add(Expr::Lam(t, body))
            }
            Formula::Quant(Quantifier::All, b, f) => {
                let t = self.ty(&b.ty)?;
                self.scope.push(Slot::Sym(Symbol::Bound(b.id)));
                let body = self.prove(f, hs, depth + 1)?;
                self.scope.pop();
                self.add(Expr::Lam(t, body))
            }
            Formula::Quant(Quantifier::Exists, _, _) => Err(Verdict::Unsupported),
            Formula::Atom(_) => Err(Verdict::NotFound),
        }
    }
    fn wrap(&mut self, params: &[(Slot, Option<Ty>)], f: &F, proof: bool) -> R<Id> {
        if self.scope.len() >= MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        if let Some(((slot, t), rest)) = params.split_first() {
            let a = match t {
                Some(t) => self.ty(t)?,
                None => self.add(Expr::Sort(1))?,
            };
            self.scope.push(*slot);
            let b = self.wrap(rest, f, proof)?;
            self.scope.pop();
            self.add(if proof {
                Expr::Lam(a, b)
            } else {
                Expr::Pi(a, b)
            })
        } else if proof {
            self.prove(f, &mut vec![], 0)
        } else {
            self.formula(f, 0)
        }
    }
}
fn checked_declaration(doc: &Document, index: usize) -> R<(Arena, Definition)> {
    let f = &doc.statements.get(index).ok_or(Verdict::Rejected)?.formula;
    let env = &doc.revision.environment;
    let mut params: Vec<_> = env
        .domains()
        .into_iter()
        .map(|d| (Slot::Domain(d), None))
        .collect();
    params.extend(
        env.parameters()
            .into_iter()
            .enumerate()
            .map(|(i, (_, t))| (Slot::Sym(Symbol::Param(i)), Some(t))),
    );
    let mut l = Lower {
        arena: Arena::default(),
        scope: vec![],
    };
    let ty = l.wrap(&params, f, false)?;
    let value = l.wrap(&params, f, true)?;
    l.arena.check_closed(ty, value).map_err(ir_error)?;
    Ok((l.arena, Definition { ty, value }))
}

pub fn rust_check(doc: &Document, index: usize) -> Verdict {
    match checked_declaration(doc, index) {
        Ok(_) => Verdict::Verified,
        Err(v) => v,
    }
}

/// Export exactly the selected, elaborated source statement's checked proof.
/// The certificate proves the IR; source identity must be established by
/// re-elaborating the original source/environment, not trusting a filename.
pub fn certificate(doc: &Document, index: usize) -> R<Vec<u8>> {
    let (arena, decl) = checked_declaration(doc, index)?;
    lojban_proof::certificate::encode(arena.nodes(), &[decl]).map_err(|e| {
        if e == lojban_proof::certificate::Error::Limit {
            Verdict::Limit
        } else {
            Verdict::Rejected
        }
    })
}

fn ir_error(error: Error) -> Verdict {
    if error == Error::Limit {
        Verdict::Limit
    } else {
        Verdict::Rejected
    }
}
