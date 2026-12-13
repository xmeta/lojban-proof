//! Fixed differential smoke corpus, not a general-purpose Lean exporter.
use lojban_proof::{
    check,
    search::{prove, SearchResult, Witness},
    Rule, Type,
};

fn ty(types: &[Type], id: usize) -> String {
    match types[id] {
        Type::Atom(n) => format!("P{n}"),
        Type::Arrow(a, b) => format!("({} -> {})", ty(types, a), ty(types, b)),
    }
}

fn term(w: &Witness, id: usize, depth: usize) -> String {
    let node = w.terms[id];
    match node.rule {
        Rule::Hyp(index) => format!("h{}", depth.checked_sub(index + 1).unwrap()),
        Rule::Intro(body) => {
            let Type::Arrow(domain, _) = w.types[node.ty] else {
                panic!("bad introduction")
            };
            format!(
                "(fun (h{depth} : {}) => {})",
                ty(&w.types, domain),
                term(w, body, depth + 1)
            )
        }
        Rule::Apply(f, a) => format!("({} {})", term(w, f, depth), term(w, a, depth)),
    }
}

fn case(name: &str, types: &[Type], goal: usize, expected: &str) {
    // The original input goal, not a goal inferred from the witness,
    // determines the theorem statement. Keep independently written expectations.
    assert_eq!(ty(types, goal), expected);
    let SearchResult::Found(w) = prove(types, goal) else {
        panic!("no proof: {name}")
    };
    assert_eq!(check(&w.types, &w.terms, w.goal, w.root), Ok(()));
    assert_eq!(ty(&w.types, w.goal), expected);
    println!(
        "theorem {name} (P0 P1 P2 : Prop) : {expected} := {}",
        term(&w, w.root, 0)
    );
    println!("#print axioms {name}");
}

fn main() {
    use Type::{Arrow as F, Atom as A};
    println!("set_option warningAsError true");
    println!("set_option linter.unusedVariables false");
    case("identity", &[A(0), F(0, 0)], 1, "(P0 -> P0)");
    case(
        "constant",
        &[A(0), A(1), F(1, 0), F(0, 2)],
        3,
        "(P0 -> (P1 -> P0))",
    );
    case(
        "composition",
        &[
            A(0),
            A(1),
            A(2),
            F(1, 2),
            F(0, 1),
            F(0, 2),
            F(4, 5),
            F(3, 6),
        ],
        7,
        "((P1 -> P2) -> ((P0 -> P1) -> (P0 -> P2)))",
    );
    case(
        "backtracking",
        &[
            A(0),
            A(1),
            A(2),
            F(0, 1),
            F(2, 1),
            F(4, 1),
            F(3, 5),
            F(0, 6),
        ],
        7,
        "(P0 -> ((P0 -> P1) -> ((P2 -> P1) -> P1)))",
    );
    case(
        "higherOrder",
        &[A(0), F(0, 0), F(1, 1)],
        2,
        "((P0 -> P0) -> (P0 -> P0))",
    );
}
