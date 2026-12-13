//! Observational probe for the pinned PEG; parsing is not elaboration.
#![forbid(unsafe_code)]
use lojban_peg_rs::{LojbanParser, StartRule};

fn main() {
    let mut parser = Box::new(LojbanParser::new());
    let mut sources: Vec<String> = std::env::args().skip(1).collect();
    if sources.is_empty() {
        sources = [
            "broda xi pa",
            "broda xipa",
            "brode xi pa",
            "broda xi pa no",
            "broda xi pano",
            "broda xi no pa",
            "broda xi pa boi",
            "broda xi by",
            "broda xi vei pa ve'o",
            "klama cei broda xi pa",
            "mi klama cei broda xi pa le zarci .i do broda xi pa",
            "da cu prami cei broda xi pa de .i de cu broda xi pa da",
            "ro bu'a zo'u da bu'a",
            "su'o bu'a xi pa zo'u da bu'a xi pa de",
            "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei",
            "ro bu'a ro bu'e ro da ro de zo'u da bu'a de",
            "ro bu'a xi pa ro da xi pa zo'u da xi pa cu bu'a xi pa",
            "ro bu'a zo'u ro da zo'u da cu bu'a",
            "bu'a zo'u bu'a",
            "bu'a",
            "klama .i cadzu .i go'i .i go'e .i go'i xi re",
            "go'a",
            "go'i xi no",
            "lo du'u no'a kei cu nibli lo du'u nei kei",
            "lo du'u go'i kei cu nibli lo du'u go'e kei",
            "da cu prami de .i de cu go'i",
            "da na prami de .i go'i",
            "da pu prami de .i go'i ra'o",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
    }
    for source in sources {
        let end = parser.parse_bytes_ast(source.as_bytes(), StartRule::LojbanText);
        println!(
            "SOURCE\t{source}\t{end}/{}\tlimit={}\ttruncated={}",
            source.len(),
            parser.limit_error().is_some(),
            parser.ast_truncated()
        );
        let mut stack = Vec::new();
        for event in parser.ast_events() {
            let name = event.rule_name().unwrap_or("?");
            let pos = event.pos as usize;
            if event.is_exit {
                let (rule, start, depth) = stack.pop().expect("balanced parser events");
                assert_eq!(rule, name);
                if start != pos {
                    println!("{depth}\t{name}\t{start}..{pos}\t{}", &source[start..pos]);
                }
            } else {
                stack.push((name, pos, stack.len()));
            }
        }
        assert!(stack.is_empty());
    }
}
