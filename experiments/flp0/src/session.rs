//! Lojban-native interactive implication proofs for FLP-0 (#50, phase 1).
//!
//! The proposition comes from validated FLP-0 source. Every goal and
//! hypothesis is a subformula occurrence of that source, so it is shown as
//! canonical FLP-0 Lojban, as P-notation and with the exact original byte
//! range and text. The tactic language is explicit and small (see
//! docs/flp0-session.md); it is not Lojban and has no implicit abbreviations.
//! Tactics only build a candidate. PROVED is printed only after the Rust
//! kernel checks the assembled proof term against the source goal.
use crate::bridge::{lower, Failure};
use crate::profile::Parsed;
use lojban_proof::{check, Rule, Term, Type, TypeId};

pub(crate) const MAX_COMMANDS: usize = 256;
pub(crate) const MAX_HYPOTHESES: usize = 16;
const MAX_OUTPUT: usize = 1 << 20;

#[derive(Clone, Debug)]
enum Solution {
    // The hypothesis name lives in the child goal's context.
    Intro(usize),
    Apply(String, usize),
    Exact(String),
}

#[derive(Clone, Debug)]
struct Goal {
    hyps: Vec<(String, TypeId)>,
    target: TypeId,
}

#[derive(Clone, Debug, Default)]
struct State {
    goals: Vec<Goal>,
    solutions: Vec<Option<Solution>>,
    // Indices into goals that are still open, focused goal first.
    open: Vec<usize>,
    steps: Vec<String>,
}

struct Session<'a> {
    types: Vec<Type>,
    root: TypeId,
    parsed: &'a Parsed,
    source: &'a str,
    out: String,
}

fn atom(n: u32) -> &'static str {
    ["broda", "brode", "brodi"][n as usize]
}

impl Session<'_> {
    fn push(&mut self, s: &str) -> Result<(), Failure> {
        if self.out.len() + s.len() > MAX_OUTPUT {
            return Err(Failure::Limit);
        }
        self.out.push_str(s);
        Ok(())
    }
    fn lojban(&self, id: TypeId) -> String {
        match self.types[id] {
            Type::Atom(n) => atom(n).to_owned(),
            Type::Arrow(a, b) => format!(
                "lo du'u {} kei cu nibli lo du'u {} kei",
                self.lojban(a),
                self.lojban(b)
            ),
        }
    }
    fn lean(&self, id: TypeId, top: bool) -> String {
        match self.types[id] {
            Type::Atom(n) => format!("P{n}"),
            Type::Arrow(a, b) if top => {
                format!("{} -> {}", self.lean(a, false), self.lean(b, true))
            }
            Type::Arrow(a, b) => format!("({} -> {})", self.lean(a, false), self.lean(b, true)),
        }
    }
    fn same(&self, a: TypeId, b: TypeId) -> bool {
        match (self.types[a], self.types[b]) {
            (Type::Atom(x), Type::Atom(y)) => x == y,
            (Type::Arrow(a1, b1), Type::Arrow(a2, b2)) => self.same(a1, a2) && self.same(b1, b2),
            _ => false,
        }
    }
    /// Lean form, canonical Lojban, original occurrence range and its text.
    fn describe(&self, id: TypeId) -> Result<String, Failure> {
        let span = self.parsed.spans.get(id).ok_or(Failure::Internal)?;
        let text = self.source.get(span.clone()).ok_or(Failure::Internal)?;
        Ok(format!(
            "{}\t{}\t{}..{}\t{}",
            self.lean(id, true),
            self.lojban(id),
            span.start,
            span.end,
            text
        ))
    }
    fn report(&mut self, state: &State) -> Result<(), Failure> {
        if state.open.is_empty() {
            return Ok(());
        }
        self.push(&format!("OPEN\t{}\n", state.open.len()))?;
        for (n, &g) in state.open.iter().enumerate() {
            let goal = &state.goals[g];
            for (name, ty) in &goal.hyps {
                let line = format!("hyp\t{}\t{name}\t{}\n", n + 1, self.describe(*ty)?);
                self.push(&line)?;
            }
            let line = format!("goal\t{}\t{}\n", n + 1, self.describe(goal.target)?);
            self.push(&line)?;
        }
        Ok(())
    }

    /// Apply one tactic to the focused goal, or explain the rejection.
    fn step(&self, state: &State, command: &str) -> Result<State, String> {
        let words: Vec<&str> = command.split(' ').collect();
        let &focus = state.open.first().ok_or("no open goal")?;
        let goal = state.goals[focus].clone();
        let hyp = |name: &str| {
            goal.hyps
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, t)| *t)
                .ok_or(format!("unknown hypothesis {name}"))
        };
        let mut next = state.clone();
        next.open.remove(0);
        let add = |next: &mut State, g: Goal| {
            next.goals.push(g);
            next.solutions.push(None);
            next.goals.len() - 1
        };
        let solution = match words.as_slice() {
            ["intro", name] => {
                let valid = name
                    .strip_prefix('h')
                    .and_then(|n| n.parse::<usize>().ok())
                    .is_some_and(|n| n < MAX_HYPOTHESES && *name == format!("h{n}"));
                if !valid {
                    return Err("intro takes h0 through h15".into());
                }
                if goal.hyps.iter().any(|(n, _)| n == name) {
                    return Err(format!("{name} is already in scope"));
                }
                let Type::Arrow(a, b) = self.types[goal.target] else {
                    return Err("goal is not an implication (nibli)".into());
                };
                let mut hyps = goal.hyps.clone();
                hyps.push(((*name).to_owned(), a));
                let child = add(&mut next, Goal { hyps, target: b });
                next.open.insert(0, child);
                Solution::Intro(child)
            }
            ["exact", name] => {
                let t = hyp(name)?;
                if !self.same(t, goal.target) {
                    return Err(format!("{name} does not have the goal's type"));
                }
                Solution::Exact((*name).to_owned())
            }
            ["apply", name] => {
                let t = hyp(name)?;
                let Type::Arrow(a, b) = self.types[t] else {
                    return Err(format!("{name} is not an implication (nibli)"));
                };
                if !self.same(b, goal.target) {
                    return Err(format!("{name} does not conclude the goal"));
                }
                let child = add(
                    &mut next,
                    Goal {
                        hyps: goal.hyps.clone(),
                        target: a,
                    },
                );
                next.open.insert(0, child);
                Solution::Apply((*name).to_owned(), child)
            }
            _ => return Err("expected intro hN, exact NAME or apply NAME".into()),
        };
        next.solutions[focus] = Some(solution);
        next.steps.push(command.to_owned());
        Ok(next)
    }

    /// Assemble the proof term from the solved goal tree.
    fn term(
        &self,
        state: &State,
        g: usize,
        terms: &mut Vec<Term>,
        depth: usize,
    ) -> Result<usize, Failure> {
        if depth >= lojban_proof::MAX_DEPTH || terms.len() >= lojban_proof::MAX_NODES {
            return Err(Failure::Limit);
        }
        let goal = &state.goals[g];
        let hyp = |terms: &mut Vec<Term>, name: &str| -> Result<usize, Failure> {
            let pos = goal
                .hyps
                .iter()
                .rposition(|(n, _)| n == name)
                .ok_or(Failure::Internal)?;
            terms.push(Term {
                ty: goal.hyps[pos].1,
                rule: Rule::Hyp(goal.hyps.len() - 1 - pos),
            });
            Ok(terms.len() - 1)
        };
        let rule = match state.solutions[g].as_ref().ok_or(Failure::Internal)? {
            Solution::Exact(name) => return hyp(terms, name),
            Solution::Intro(child) => Rule::Intro(self.term(state, *child, terms, depth + 1)?),
            Solution::Apply(name, child) => {
                let arg = self.term(state, *child, terms, depth + 1)?;
                let f = hyp(terms, name)?;
                Rule::Apply(f, arg)
            }
        };
        terms.push(Term {
            ty: goal.target,
            rule,
        });
        Ok(terms.len() - 1)
    }
}

/// Run a session over validated FLP-0 source. Each command line is a tactic,
/// `undo` (drop the last accepted tactic) or `show` (print the replay). A
/// rejected tactic leaves the last accepted prefix unchanged. Returns the
/// transcript and whether the kernel verified a complete proof.
pub(crate) fn run(
    parsed: &Parsed,
    source: &str,
    commands: &str,
) -> Result<(String, bool), Failure> {
    let mut types = Vec::new();
    let root = lower(&parsed.formula, &mut types, 0)?;
    if types.len() != parsed.spans.len() || parsed.spans[root] != (0..source.len()) {
        return Err(Failure::Internal);
    }
    let mut s = Session {
        types,
        root,
        parsed,
        source,
        out: String::new(),
    };
    let mut history = vec![State {
        goals: vec![Goal {
            hyps: vec![],
            target: root,
        }],
        solutions: vec![None],
        open: vec![0],
        steps: vec![],
    }];
    s.push("ELABORATED\n")?;
    s.report(&history[0])?;
    let mut verified = false;
    for (n, line) in commands.lines().enumerate() {
        if n >= MAX_COMMANDS {
            s.push("LIMIT\tcommand limit\n")?;
            return Ok((s.out, false));
        }
        let command = line.trim_end_matches('\r');
        if command.is_empty() {
            continue;
        }
        let current = history.last().ok_or(Failure::Internal)?.clone();
        s.push(&format!("> {command}\n"))?;
        match command {
            "undo" if history.len() > 1 => {
                history.pop();
                verified = false;
                s.push("UNDONE\n")?;
                let state = history.last().ok_or(Failure::Internal)?.clone();
                s.report(&state)?;
            }
            "undo" => s.push("REJECTED\tnothing to undo\n")?,
            "show" => {
                s.push("REPLAY\n")?;
                for step in &current.steps {
                    s.push(&format!("{step}\n"))?;
                }
            }
            _ if current.open.is_empty() => s.push("REJECTED\tno open goal\n")?,
            _ => match s.step(&current, command) {
                Err(reason) => {
                    s.push(&format!("REJECTED\t{reason}\n"))?;
                    s.report(&current)?;
                }
                Ok(next) => {
                    if next.open.is_empty() {
                        let mut terms = Vec::new();
                        let proof = s.term(&next, 0, &mut terms, 0)?;
                        // The kernel, not the tactic engine, decides success.
                        match check(&s.types, &terms, s.root, proof) {
                            Ok(()) => {
                                s.push("PROVED\tRUST_VERIFIED; LEAN_NOT_RUN\n")?;
                                verified = true;
                            }
                            Err(lojban_proof::Error::Limit) => return Err(Failure::Limit),
                            Err(_) => return Err(Failure::CheckerRejected),
                        }
                    } else {
                        s.push("ACCEPTED\n")?;
                        s.report(&next)?;
                    }
                    history.push(next);
                }
            },
        }
    }
    Ok((s.out, verified))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profile::Formula;

    fn arrow(a: Formula, b: Formula) -> Formula {
        Formula::Arrow(Box::new(a), Box::new(b))
    }

    // lo du'u broda kei cu nibli lo du'u broda kei, spans in lowering order.
    fn identity() -> (Parsed, &'static str) {
        let src = "lo du'u broda kei cu nibli lo du'u broda kei";
        let parsed = Parsed {
            formula: arrow(Formula::Atom(0), Formula::Atom(0)),
            spans: vec![8..13, 35..40, 0..src.len()],
        };
        (parsed, src)
    }

    #[test]
    fn identity_maps_goals_to_source_and_needs_the_kernel() {
        let (p, src) = identity();
        let (out, ok) = run(&p, src, "exact h0\nintro h0\nexact h0\nshow\n").unwrap();
        assert!(ok);
        let expected = "ELABORATED\n\
OPEN\t1\n\
goal\t1\tP0 -> P0\tlo du'u broda kei cu nibli lo du'u broda kei\t0..44\tlo du'u broda kei cu nibli lo du'u broda kei\n\
> exact h0\n\
REJECTED\tunknown hypothesis h0\n\
OPEN\t1\n\
goal\t1\tP0 -> P0\tlo du'u broda kei cu nibli lo du'u broda kei\t0..44\tlo du'u broda kei cu nibli lo du'u broda kei\n\
> intro h0\n\
ACCEPTED\n\
OPEN\t1\n\
hyp\t1\th0\tP0\tbroda\t8..13\tbroda\n\
goal\t1\tP0\tbroda\t35..40\tbroda\n\
> exact h0\n\
PROVED\tRUST_VERIFIED; LEAN_NOT_RUN\n\
> show\n\
REPLAY\n\
intro h0\n\
exact h0\n";
        assert_eq!(out, expected);
    }

    #[test]
    fn apply_creates_a_premise_goal_and_undo_restores_the_prefix() {
        // (P1 -> P0) -> P1 -> P0: spans are synthetic but well formed.
        let f = arrow(
            arrow(Formula::Atom(1), Formula::Atom(0)),
            arrow(Formula::Atom(1), Formula::Atom(0)),
        );
        let src = "0123456789abcdefghij";
        let p = Parsed {
            formula: f,
            spans: vec![0..1, 1..2, 0..2, 3..4, 4..5, 3..5, 0..src.len()],
        };
        let script = "intro h0\nintro h1\napply h1\napply h0\nexact h0\nundo\napply h0\nexact h1\n";
        let (out, ok) = run(&p, src, script).unwrap();
        assert!(ok, "{out}");
        assert!(out.contains("> apply h1\nREJECTED\th1 is not an implication (nibli)\n"));
        assert!(out.contains("> apply h0\nACCEPTED\nOPEN\t1\n"));
        assert!(out.contains("goal\t1\tP1\tbrode\t0..1\t0\n"));
        assert!(out.contains("> exact h0\nREJECTED\th0 does not have the goal's type\n"));
        assert!(out.contains("> undo\nUNDONE\n"));
        assert!(out.ends_with("> exact h1\nPROVED\tRUST_VERIFIED; LEAN_NOT_RUN\n"));
    }

    #[test]
    fn rejections_never_prove_and_limits_are_reported() {
        let (p, src) = identity();
        for script in [
            "",
            "intro h0",
            "intro h16\n",
            "intro x\n",
            "intro h00\n",
            "intro h0\nintro h0\n",
            "foo\n",
            "undo\n",
        ] {
            let (out, ok) = run(&p, src, script).unwrap();
            assert!(!ok, "{script}: {out}");
            assert!(!out.contains("PROVED"), "{script}");
        }
        let (out, _) = run(&p, src, "intro h0\nintro h1\n").unwrap();
        assert!(out.ends_with("REJECTED\tgoal is not an implication (nibli)\nOPEN\t1\nhyp\t1\th0\tP0\tbroda\t8..13\tbroda\ngoal\t1\tP0\tbroda\t35..40\tbroda\n"));
        // Undoing the last step of a finished proof reopens the goal.
        let (out, ok) = run(&p, src, "intro h0\nexact h0\nundo\n").unwrap();
        assert!(!ok);
        assert!(out.ends_with("> undo\nUNDONE\nOPEN\t1\nhyp\t1\th0\tP0\tbroda\t8..13\tbroda\ngoal\t1\tP0\tbroda\t35..40\tbroda\n"));
        let (out, _) = run(&p, src, "intro h0\nexact h0\nexact h0\n").unwrap();
        assert!(out.ends_with("REJECTED\tno open goal\n"));
        let many = "foo\n".repeat(MAX_COMMANDS + 1);
        let (out, ok) = run(&p, src, &many).unwrap();
        assert!(!ok);
        assert!(out.ends_with("LIMIT\tcommand limit\n"));
    }
}
