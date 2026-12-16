//! Internal numeric protocol for experiments/trust/report.py.
use lojban_proof::{
    dependent::{Declaration, Definition, Expr},
    trust,
};
use std::io::Read;
fn run() -> Result<(), String> {
    let mut input = String::new();
    std::io::stdin()
        .take(524289)
        .read_to_string(&mut input)
        .map_err(|_| "input")?;
    if input.len() > 524288 {
        return Err("limit".into());
    }
    let mut nodes = vec![];
    let mut decls = vec![];
    for line in input.lines() {
        let fields: Vec<_> = line.split(' ').collect();
        let n = |s: &str| s.parse::<usize>().map_err(|_| "integer");
        match fields.as_slice() {
            ["sort", a] => nodes.push(Expr::Sort(a.parse().map_err(|_| "level")?)),
            ["var", a] => nodes.push(Expr::Var(n(a)?)),
            ["global", a] => nodes.push(Expr::Global(n(a)?)),
            ["pi", a, b] => nodes.push(Expr::Pi(n(a)?, n(b)?)),
            ["lam", a, b] => nodes.push(Expr::Lam(n(a)?, n(b)?)),
            ["app", a, b] => nodes.push(Expr::App(n(a)?, n(b)?)),
            ["post", a] => decls.push(Declaration::Postulate { ty: n(a)? }),
            ["def", a, b] => decls.push(Declaration::Definition(Definition {
                ty: n(a)?,
                value: n(b)?,
            })),
            _ => return Err("record".into()),
        }
        if nodes.len() > 4096 || decls.len() > 4096 {
            return Err("limit".into());
        }
    }
    let report = trust::audit(&nodes, &decls).map_err(|e| format!("{e:?}"))?;
    for e in report.entries() {
        println!(
            "{:?}\t{}\t{:?}\t{:?}\t{:?}",
            e.kind, e.sort, e.direct, e.transitive, e.assumptions
        );
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
