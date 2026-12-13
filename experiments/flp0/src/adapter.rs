use crate::profile::{validate_events, validate_parse, Error, Parsed, MAX_BYTES};
use lojban_peg_rs::{LojbanParser, StartRule};

pub(crate) fn elaborate(parser: &mut LojbanParser, source: &str) -> Result<Parsed, Error> {
    if source.len() > MAX_BYTES {
        return Err(Error::Limit);
    }
    let end = parser.parse_bytes_ast(source.as_bytes(), StartRule::LojbanText);
    validate_parse(
        source,
        end,
        parser.limit_error().is_some(),
        parser.ast_truncated(),
    )?;
    validate_events(
        source,
        parser
            .ast_events()
            .map(|e| (e.rule_id, e.rule_name(), e.is_exit, e.pos as usize)),
    )
}
