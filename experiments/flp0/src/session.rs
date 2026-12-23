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
/// Longest accepted input line in bytes, excluding the newline.
pub(crate) const MAX_LINE_BYTES: usize = 256;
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

/// Final state of a session when its input ends or a limit stops it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Status {
    /// The kernel checked the current complete proof, after the tactic or
    /// `redo` that completed it, and no later `undo` reopened it.
    Proved,
    /// Input ended with the proof still open (not a claim of falsity).
    Open,
    /// A command, line or output budget was exceeded; never a success.
    Limit,
}

/// One response to one input line.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Reply {
    /// Output for this line, ending with `READY`; more input is accepted.
    Ready(String),
    /// Output for this line, ending with a `LIMIT` record. The session is over.
    Stopped(String),
}

/// Escape control characters and backslashes so a command echo is one record.
fn escape(command: &str) -> String {
    let mut out = String::with_capacity(command.len());
    for c in command.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            c if c.is_control() => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/// An incremental session over validated FLP-0 source. Each input line is a
/// tactic, `undo` (drop the last accepted tactic), `redo` (restore the most
/// recently undone tactic) or `show` (print the replay). A rejected tactic
/// leaves the last accepted prefix unchanged.
/// Every line, blank ones included, counts towards [`MAX_COMMANDS`].
pub(crate) struct Interactive<'a> {
    session: Session<'a>,
    history: Vec<State>,
    /// States removed by `undo`, most recent last. Cleared by any newly
    /// accepted tactic, so `redo` only restores an exact undone prefix.
    undone: Vec<State>,
    verified: bool,
    lines: usize,
    emitted: usize,
    stopped: bool,
}

impl<'a> Interactive<'a> {
    /// Elaborate the goal and return the session with its initial state.
    pub(crate) fn start(parsed: &'a Parsed, source: &'a str) -> Result<(Self, String), Failure> {
        let mut types = Vec::new();
        let root = lower(&parsed.formula, &mut types, 0)?;
        if types.len() != parsed.spans.len() || parsed.spans[root] != (0..source.len()) {
            return Err(Failure::Internal);
        }
        let mut me = Interactive {
            session: Session {
                types,
                root,
                parsed,
                source,
                out: String::new(),
            },
            history: vec![State {
                goals: vec![Goal {
                    hyps: vec![],
                    target: root,
                }],
                solutions: vec![None],
                open: vec![0],
                steps: vec![],
            }],
            undone: vec![],
            verified: false,
            lines: 0,
            emitted: 0,
            stopped: false,
        };
        me.session.push("ELABORATED\n")?;
        let first = me.history[0].clone();
        me.session.report(&first)?;
        me.session.push("READY\n")?;
        let out = me.take()?;
        Ok((me, out))
    }

    fn take(&mut self) -> Result<String, Failure> {
        let out = std::mem::take(&mut self.session.out);
        self.emitted += out.len();
        if self.emitted > MAX_OUTPUT {
            return Err(Failure::Limit);
        }
        Ok(out)
    }

    fn stop(&mut self, reason: &str) -> Result<Reply, Failure> {
        self.stopped = true;
        self.verified = false;
        self.session.out.clear();
        self.session.push(&format!("LIMIT\t{reason}\n"))?;
        Ok(Reply::Stopped(self.take()?))
    }

    /// Process one line, without its `\n`. A trailing `\r` is ignored.
    ///
    /// An `Err` (output budget, kernel rejection, internal error) ends the
    /// session like a limit: later calls return `Err(Failure::Internal)`
    /// and [`Interactive::status`] is never `Proved` again.
    pub(crate) fn line(&mut self, raw: &[u8]) -> Result<Reply, Failure> {
        if self.stopped {
            return Err(Failure::Internal);
        }
        let reply = self.answer(raw);
        if reply.is_err() {
            self.stopped = true;
            self.verified = false;
        }
        reply
    }

    fn answer(&mut self, raw: &[u8]) -> Result<Reply, Failure> {
        if self.lines >= MAX_COMMANDS {
            return self.stop("command limit");
        }
        self.lines += 1;
        if raw.len() > MAX_LINE_BYTES {
            return self.stop("line limit");
        }
        let raw = raw.strip_suffix(b"\r").unwrap_or(raw);
        if raw.is_empty() {
            self.session.push("READY\n")?;
            return Ok(Reply::Ready(self.take()?));
        }
        let Ok(command) = std::str::from_utf8(raw) else {
            self.session
                .push("> \u{fffd}\nREJECTED\tcommand is not UTF-8\nREADY\n")?;
            return Ok(Reply::Ready(self.take()?));
        };
        self.command(command)?;
        self.session.push("READY\n")?;
        Ok(Reply::Ready(self.take()?))
    }

    fn command(&mut self, command: &str) -> Result<(), Failure> {
        let s = &mut self.session;
        let current = self.history.last().ok_or(Failure::Internal)?.clone();
        s.push(&format!("> {}\n", escape(command)))?;
        match command {
            "undo" if self.history.len() > 1 => {
                let undone = self.history.pop().ok_or(Failure::Internal)?;
                self.undone.push(undone);
                self.verified = false;
                s.push("UNDONE\n")?;
                let state = self.history.last().ok_or(Failure::Internal)?.clone();
                s.report(&state)?;
            }
            "undo" => s.push("REJECTED\tnothing to undo\n")?,
            "redo" => match self.undone.pop() {
                None => s.push("REJECTED\tnothing to redo\n")?,
                Some(next) => {
                    s.push("REDONE\n")?;
                    if next.open.is_empty() {
                        // A restored complete proof is checked again; no
                        // earlier kernel result is reused.
                        Self::verify(s, &next)?;
                        self.verified = true;
                    } else {
                        s.report(&next)?;
                    }
                    self.history.push(next);
                }
            },
            "show" => {
                s.push("REPLAY\n")?;
                for step in &current.steps {
                    s.push(&format!("{step}\n"))?;
                }
            }
            _ if current.open.is_empty() => s.push("REJECTED\tno open goal\n")?,
            _ => match s.step(&current, command) {
                Err(reason) => {
                    // Reasons can quote user text (a hypothesis name), so
                    // they are escaped like the echo.
                    s.push(&format!("REJECTED\t{}\n", escape(&reason)))?;
                    s.report(&current)?;
                }
                Ok(next) => {
                    if next.open.is_empty() {
                        Self::verify(s, &next)?;
                        self.verified = true;
                    } else {
                        s.push("ACCEPTED\n")?;
                        s.report(&next)?;
                    }
                    self.undone.clear();
                    self.history.push(next);
                }
            },
        }
        Ok(())
    }

    /// Assemble the proof term of a state without open goals and check it.
    /// The kernel, not the tactic engine, decides success.
    fn verify(s: &mut Session<'_>, state: &State) -> Result<(), Failure> {
        let mut terms = Vec::new();
        let proof = s.term(state, 0, &mut terms, 0)?;
        match check(&s.types, &terms, s.root, proof) {
            Ok(()) => s.push("PROVED\tRUST_VERIFIED; LEAN_NOT_RUN\n"),
            Err(lojban_proof::Error::Limit) => Err(Failure::Limit),
            Err(_) => Err(Failure::CheckerRejected),
        }
    }

    /// Status if input ended now. After an `Err` from [`Interactive::line`]
    /// this is `Limit`: the session ended without a success.
    pub(crate) fn status(&self) -> Status {
        match (self.stopped, self.verified) {
            (true, _) => Status::Limit,
            (false, true) => Status::Proved,
            (false, false) => Status::Open,
        }
    }
}

/// Batch form: feed every line of `commands` and return the transcript and
/// final status. Used by tests; the CLI drives [`Interactive`] line by line.
#[cfg(test)]
pub(crate) fn run(
    parsed: &Parsed,
    source: &str,
    commands: &str,
) -> Result<(String, Status), Failure> {
    let (mut session, mut out) = Interactive::start(parsed, source)?;
    for line in commands.split_inclusive('\n') {
        let line = line.strip_suffix('\n').unwrap_or(line);
        match session.line(line.as_bytes())? {
            Reply::Ready(text) => out.push_str(&text),
            Reply::Stopped(text) => {
                out.push_str(&text);
                break;
            }
        }
    }
    Ok((out, session.status()))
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
        let (out, status) = run(&p, src, "exact h0\nintro h0\nexact h0\nshow\n").unwrap();
        assert_eq!(status, Status::Proved);
        let goal = "goal\t1\tP0 -> P0\tlo du'u broda kei cu nibli lo du'u broda kei\t0..44\tlo du'u broda kei cu nibli lo du'u broda kei\n";
        let expected = format!(
            "ELABORATED\nOPEN\t1\n{goal}READY\n\
> exact h0\nREJECTED\tunknown hypothesis h0\nOPEN\t1\n{goal}READY\n\
> intro h0\nACCEPTED\nOPEN\t1\nhyp\t1\th0\tP0\tbroda\t8..13\tbroda\ngoal\t1\tP0\tbroda\t35..40\tbroda\nREADY\n\
> exact h0\nPROVED\tRUST_VERIFIED; LEAN_NOT_RUN\nREADY\n\
> show\nREPLAY\nintro h0\nexact h0\nREADY\n"
        );
        assert_eq!(out, expected);
    }

    #[test]
    fn redo_restores_undone_steps_and_rechecks_a_completed_proof() {
        let (p, src) = identity();
        let hyp =
            "OPEN\t1\nhyp\t1\th0\tP0\tbroda\t8..13\tbroda\ngoal\t1\tP0\tbroda\t35..40\tbroda\n";
        let proved = "PROVED\tRUST_VERIFIED; LEAN_NOT_RUN\n";
        // Undo both steps, then redo them: the final redo reruns the kernel.
        let (out, status) = run(
            &p,
            src,
            "intro h0\nexact h0\nundo\nundo\nredo\nredo\nshow\n",
        )
        .unwrap();
        assert_eq!(status, Status::Proved);
        assert!(out.contains(&format!("> redo\nREDONE\n{hyp}READY\n")));
        assert!(out.contains(&format!("> redo\nREDONE\n{proved}READY\n")));
        assert!(out.ends_with("> show\nREPLAY\nintro h0\nexact h0\nREADY\n"));
        assert_eq!(out.matches(proved).count(), 2);

        // Nothing to redo at the start, after a redo, or after the redone
        // proof; a rejection changes nothing and leaves redo available.
        let (out, status) = run(
            &p,
            src,
            "redo\nintro h0\nexact h0\nredo\nundo\nexact h9\nredo\nredo\n",
        )
        .unwrap();
        assert_eq!(status, Status::Proved);
        assert_eq!(out.matches("REJECTED\tnothing to redo\n").count(), 3);
        assert!(out.contains("REJECTED\tunknown hypothesis h9\n"));

        // A newly accepted tactic discards the undone branch.
        let (out, status) = run(&p, src, "intro h0\nundo\nintro h1\nredo\n").unwrap();
        assert_eq!(status, Status::Open);
        assert!(out.ends_with("> redo\nREJECTED\tnothing to redo\nREADY\n"));
        let (out, _) = run(
            &p,
            src,
            "intro h0\nexact h0\nundo\nundo\nintro h1\nredo\nshow\n",
        )
        .unwrap();
        assert!(
            out.ends_with("REJECTED\tnothing to redo\nREADY\n> show\nREPLAY\nintro h1\nREADY\n")
        );

        // show, blank lines and a rejected undo keep the undone steps.
        let script = "intro h0\nexact h0\nundo\nundo\nshow\n\nundo\nredo\n\nredo\n";
        let (out, status) = run(&p, src, script).unwrap();
        assert_eq!(status, Status::Proved);
        assert_eq!(out.matches(proved).count(), 2);
        assert!(out.contains("> show\nREPLAY\nREADY\n"));
        assert!(out.contains("> undo\nREJECTED\tnothing to undo\nREADY\n"));
        // A rejected redo prints no state.
        let (out, _) = run(&p, src, "intro h0\nredo\n").unwrap();
        assert!(out.ends_with("> redo\nREJECTED\tnothing to redo\nREADY\n"));

        // Undo after a redone proof reopens it again.
        let (_, status) = run(&p, src, "intro h0\nexact h0\nundo\nredo\nundo\n").unwrap();
        assert_eq!(status, Status::Open);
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
        let (out, status) = run(&p, src, script).unwrap();
        assert_eq!(status, Status::Proved, "{out}");
        assert!(out.contains("> apply h1\nREJECTED\th1 is not an implication (nibli)\n"));
        assert!(out.contains("> apply h0\nACCEPTED\nOPEN\t1\n"));
        assert!(out.contains("goal\t1\tP1\tbrode\t0..1\t0\n"));
        assert!(out.contains("> exact h0\nREJECTED\th0 does not have the goal's type\n"));
        assert!(out.contains("> undo\nUNDONE\n"));
        assert!(out.ends_with("> exact h1\nPROVED\tRUST_VERIFIED; LEAN_NOT_RUN\nREADY\n"));
    }

    #[test]
    fn rejections_never_prove_and_limits_are_reported() {
        let (p, src) = identity();
        let state = "OPEN\t1\nhyp\t1\th0\tP0\tbroda\t8..13\tbroda\ngoal\t1\tP0\tbroda\t35..40\tbroda\nREADY\n";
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
            let (out, status) = run(&p, src, script).unwrap();
            assert_eq!(status, Status::Open, "{script}: {out}");
            assert!(!out.contains("PROVED"), "{script}");
        }
        let (out, _) = run(&p, src, "intro h0\nintro h1\n").unwrap();
        assert!(out.ends_with(&format!(
            "REJECTED\tgoal is not an implication (nibli)\n{state}"
        )));
        // Undoing the last step of a finished proof reopens the goal.
        let (out, status) = run(&p, src, "intro h0\nexact h0\nundo\n").unwrap();
        assert_eq!(status, Status::Open);
        assert!(out.ends_with(&format!("> undo\nUNDONE\n{state}")));
        let (out, _) = run(&p, src, "intro h0\nexact h0\nexact h0\n").unwrap();
        assert!(out.ends_with("REJECTED\tno open goal\nREADY\n"));
    }

    #[test]
    fn command_budget_is_a_limit_even_after_a_proof() {
        let (p, src) = identity();
        // Exactly MAX_COMMANDS lines, blank lines included, is accepted.
        let fill = "\n".repeat(MAX_COMMANDS - 2);
        let (out, status) = run(&p, src, &format!("intro h0\nexact h0\n{fill}")).unwrap();
        assert_eq!(status, Status::Proved);
        assert!(!out.contains("LIMIT"));
        // One more line stops the session and withdraws the success.
        let (out, status) = run(&p, src, &format!("intro h0\nexact h0\n{fill}foo\n")).unwrap();
        assert_eq!(status, Status::Limit);
        assert!(out.contains("PROVED\t"));
        assert!(out.ends_with("READY\nLIMIT\tcommand limit\n"));
        assert!(!out.contains("> foo"));
        let (_, status) = run(&p, src, &"foo\n".repeat(MAX_COMMANDS + 1)).unwrap();
        assert_eq!(status, Status::Limit);
        let (_, status) = run(&p, src, &"foo\n".repeat(MAX_COMMANDS)).unwrap();
        assert_eq!(status, Status::Open);
    }

    #[test]
    fn long_lines_control_characters_and_crlf() {
        let (p, src) = identity();
        let long = "x".repeat(MAX_LINE_BYTES);
        let (out, status) = run(&p, src, &format!("{long}\n")).unwrap();
        assert_eq!(status, Status::Open);
        assert!(out.contains("REJECTED\texpected"));
        let (out, status) = run(&p, src, &format!("intro h0\nexact h0\n{long}x\n")).unwrap();
        assert_eq!(status, Status::Limit);
        assert!(out.ends_with("LIMIT\tline limit\n"));
        let (out, _) = run(&p, src, "intro\th0\nfoo\\bar\u{1b}\n").unwrap();
        assert!(out.contains("> intro\\u{9}h0\nREJECTED\t"));
        assert!(out.contains("> foo\\\\bar\\u{1b}\nREJECTED\t"));
        for line in out.lines() {
            assert!(!line.contains('\u{1b}'));
        }
        // Unknown names are quoted in the reason: escaped there too.
        let script = "exact missing\tname\napply a\u{1b}b\nexact h\rx\nexact nope\n";
        let (out, status) = run(&p, src, script).unwrap();
        assert_eq!(status, Status::Open);
        assert!(out.contains("REJECTED\tunknown hypothesis missing\\u{9}name\nOPEN\t1\n"));
        assert!(out.contains("REJECTED\tunknown hypothesis a\\u{1b}b\n"));
        assert!(out.contains("REJECTED\tunknown hypothesis h\\u{d}x\n"));
        assert!(out.contains("> exact nope\nREJECTED\tunknown hypothesis nope\nOPEN\t1\n"));
        for line in out.lines() {
            assert!(!line.contains('\u{1b}') && !line.contains('\r'), "{line}");
            if let Some(rest) = line.strip_prefix("REJECTED\t") {
                assert!(!rest.contains('\t'), "{line}");
            }
        }
        let (_, status) = run(&p, src, "intro h0\r\nexact h0\r\n").unwrap();
        assert_eq!(status, Status::Proved);
        let (mut session, _) = Interactive::start(&p, src).unwrap();
        let Reply::Ready(out) = session.line(b"intro \xff").unwrap() else {
            panic!("stopped");
        };
        assert_eq!(out, "> \u{fffd}\nREJECTED\tcommand is not UTF-8\nREADY\n");
        assert_eq!(session.status(), Status::Open);
    }

    #[test]
    fn each_line_answers_before_the_next_is_read() {
        let (p, src) = identity();
        let (mut session, first) = Interactive::start(&p, src).unwrap();
        assert!(first.starts_with("ELABORATED\nOPEN\t1\ngoal\t1\tP0 -> P0\t"));
        assert!(first.ends_with("READY\n"));
        let Reply::Ready(out) = session.line(b"intro h0").unwrap() else {
            panic!("stopped");
        };
        assert!(out.ends_with("goal\t1\tP0\tbroda\t35..40\tbroda\nREADY\n"));
        assert_eq!(session.status(), Status::Open);
        let Reply::Ready(out) = session.line(b"exact h0").unwrap() else {
            panic!("stopped");
        };
        assert_eq!(
            out,
            "> exact h0\nPROVED\tRUST_VERIFIED; LEAN_NOT_RUN\nREADY\n"
        );
        assert_eq!(session.status(), Status::Proved);
    }
}
