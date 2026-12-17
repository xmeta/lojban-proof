//! Fixed synthetic theorem-application benchmark, no external dependencies.
use lojban_proof::{
    dependent::{Declaration, Definition, Expr, Expr::*},
    library::{self, ApplicationSearchOptions, Item, Linked, Module, Symbol},
};
use std::{hint::black_box, time::Instant};

fn item(name: &str, declaration: Declaration) -> Item {
    Item {
        name: name.into(),
        public: true,
        declaration,
    }
}
fn def(name: &str, ty: usize, value: usize) -> Item {
    item(name, Declaration::Definition(Definition { ty, value }))
}
struct Case {
    theorem: &'static str,
    goal: usize,
    pool: Vec<usize>,
    arity: usize,
    expected: Option<Vec<usize>>,
}
struct Corpus {
    library: Linked,
    nodes: Vec<Expr>,
    cases: Vec<Case>,
}
const SYMBOLS: &[(&str, &str)] = &[("logic", "P"), ("logic", "h"), ("logic", "Q")];

fn corpus(scenario: &str) -> Corpus {
    let mut base = Module {
        name: "logic".into(),
        version: 1,
        imports: vec![],
        symbols: vec![Symbol::Local(0)],
        nodes: vec![
            Sort(0),
            Global(0),
            Pi(1, 1),
            Var(0),
            Lam(1, 3),
            Pi(1, 2),
            Pi(1, 5),
            Pi(1, 6),
            Var(3),
            Lam(1, 8),
            Lam(1, 9),
            Lam(1, 10),
            Lam(1, 11),
            Var(1),
            Pi(3, 13),
            Pi(0, 14),
            Lam(3, 3),
            Lam(0, 16),
        ],
        items: vec![
            item("P", Declaration::Postulate { ty: 0 }),
            def("id", 2, 4),
            item("h", Declaration::Postulate { ty: 1 }),
            item("Q", Declaration::Postulate { ty: 0 }),
            def("four", 7, 12),
            def("poly", 15, 17),
        ],
    };
    if scenario == "large" {
        base.items.extend(
            (0..512).map(|i| item(&format!("unused{i}"), Declaration::Postulate { ty: 0 })),
        );
    }
    let lock = [library::lock_entry(&base).unwrap()];
    let library = library::link(&[base], &lock).unwrap();
    let mut nodes = vec![Global(0), Global(1), Global(2), Pi(0, 0), Pi(2, 2)];
    let mut cases = Vec::new();
    match scenario {
        "direct" => cases.push(Case {
            theorem: "id",
            goal: 3,
            pool: vec![2, 1, 0],
            arity: 2,
            expected: Some(vec![]),
        }),
        "mixed" | "large" => {
            for mask in 0..8 {
                let pool: Vec<_> = (0..3).filter(|i| mask & (1 << i) != 0).collect();
                for goal in [0, 2, 3, 4] {
                    let expected = match goal {
                        0 if pool.contains(&0) && pool.contains(&1) => Some(vec![0, 1]),
                        3 if pool.contains(&0) => Some(vec![0]),
                        4 if pool.contains(&2) => Some(vec![2]),
                        _ => None,
                    };
                    cases.push(Case {
                        theorem: "poly",
                        goal,
                        pool: pool.clone(),
                        arity: 2,
                        expected,
                    });
                }
            }
        }
        "deep" => cases.push(Case {
            theorem: "four",
            goal: 0,
            pool: vec![0, 1],
            arity: 4,
            expected: Some(vec![1; 4]),
        }),
        "wide-miss" => {
            nodes.extend([Global(0); 10]);
            cases.push(Case {
                theorem: "id",
                goal: 2,
                pool: (5..15).collect(),
                arity: 2,
                expected: None,
            });
        }
        _ => panic!("unknown scenario"),
    }
    Corpus {
        library,
        nodes,
        cases,
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Summary {
    attempts: usize,
    hits: usize,
    misses: usize,
}
fn run(c: &Corpus, pruned: bool) -> Summary {
    let mut summary = Summary {
        attempts: 0,
        hits: 0,
        misses: 0,
    };
    for case in &c.cases {
        let options = ApplicationSearchOptions {
            max_arguments: case.arity,
            max_attempts: 128,
        };
        let theorem = ("logic", case.theorem);
        let result = if pruned {
            c.library.search_theorem_application_pruned(
                theorem, SYMBOLS, &c.nodes, case.goal, &case.pool, options,
            )
        } else {
            c.library.search_theorem_application(
                theorem, SYMBOLS, &c.nodes, case.goal, &case.pool, options,
            )
        }
        .expect("fixed corpus must complete without a resource limit");
        assert_eq!(result.arguments(), case.expected.as_deref());
        summary.attempts += result.attempts();
        if let Some(proof) = result.proof() {
            assert_eq!(
                proof.report().entries()[proof.ordinal()].kind,
                lojban_proof::trust::Kind::Theorem
            );
            black_box(proof);
            summary.hits += 1;
        } else {
            summary.misses += 1;
        }
    }
    summary
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(
        args.len(),
        4,
        "usage: search_benchmark baseline|pruned SCENARIO ITERATIONS"
    );
    let pruned = match args[1].as_str() {
        "baseline" => false,
        "pruned" => true,
        _ => panic!("unknown mode"),
    };
    let iterations: usize = args[3].parse().expect("positive iterations");
    assert!((1..=10000).contains(&iterations));
    let c = corpus(&args[2]);
    // Warm up outside timed section. Whole-process RSS includes setup.
    let expected = run(&c, pruned);
    let start = Instant::now();
    for _ in 0..iterations {
        assert_eq!(black_box(run(black_box(&c), pruned)), expected);
    }
    let ns = start.elapsed().as_nanos();
    println!(
        "{},{},{},{},{},{}",
        c.cases.len(),
        expected.hits,
        expected.misses,
        expected.attempts,
        iterations,
        ns
    );
}
