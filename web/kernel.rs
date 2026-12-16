//! Browser bridge. The independent PEG module supplies raw (tag, position) pairs.
#[path = "../experiments/flp0/src/bridge.rs"]
mod bridge;
#[path = "../examples/editor_kernel.rs"]
mod editor;
#[path = "../experiments/flp0/src/profile.rs"]
mod profile;

use profile::{validate_events, validate_parse, Error, MAX_BYTES};
use std::cell::RefCell;

#[derive(Default)]
struct Request {
    source: Vec<u8>,
    events: Vec<(u32, usize)>,
    overflow: bool,
    output: String,
    // LPFLP001 bytes, present only after a checked proof of this request.
    certificate: Vec<u8>,
}

thread_local! {static STATE: RefCell<Request> = RefCell::default();}

#[no_mangle]
pub extern "C" fn begin() {
    STATE.with(|s| {
        s.take();
    });
}

#[no_mangle]
pub extern "C" fn byte(value: u8) {
    STATE.with_borrow_mut(|s| {
        if s.source.len() < MAX_BYTES {
            s.source.push(value);
        } else {
            s.overflow = true;
        }
    })
}

#[no_mangle]
pub extern "C" fn event(tag: u32, pos: usize) {
    STATE.with_borrow_mut(|s| {
        if s.events.len() < 16384 {
            s.events.push((tag, pos));
        } else {
            s.overflow = true;
        }
    })
}

fn solve(s: &mut Request, end: i32, limited: bool, truncated: bool) -> Result<u32, Error> {
    s.output.clear();
    s.certificate.clear();
    if s.overflow {
        return Err(Error::Limit);
    }
    let source = std::str::from_utf8(&s.source).map_err(|_| Error::Syntax)?;
    validate_parse(source, end, limited, truncated)?;
    let parsed = validate_events(
        source,
        s.events.iter().map(|&(tag, pos)| {
            let id = tag >> 1;
            (id, peg_names::ast_rule_name(id), tag & 1 != 0, pos)
        }),
    )?;
    s.output = bridge::explain(&parsed, source).map_err(|_| Error::Limit)?;
    // A proof-search cutoff must not hide a cheap, checked refutation.
    use lojban_proof::countermodel::Search;
    match bridge::find_model(&parsed.formula) {
        Ok(Search::RefutedWithModel(model)) => {
            // Fixed P0, P1, P2 order, checked by countermodel::verify.
            s.output.push('\0');
            for (_, value) in model {
                s.output.push(if value { '1' } else { '0' });
            }
            return Ok(9);
        }
        Ok(Search::NoCountermodelWithinBound) => {}
        Ok(Search::Limit) | Err(bridge::Failure::Limit) => return Err(Error::Limit),
        Err(_) => return Ok(7),
    }
    // The envelope is built from the checked witness and rechecked against
    // the goal lowered again from these exact source bytes before export.
    let proved = bridge::certify(&parsed.formula)
        .and_then(|proof| Ok((proof, bridge::source_certificate(&parsed, source)?)));
    match proved {
        Ok((proof, certificate)) => {
            s.output.push('\0');
            s.output.push_str(&proof);
            s.certificate = certificate;
            Ok(0)
        }
        Err(bridge::Failure::NotFound) => Ok(1),
        Err(bridge::Failure::Limit) => Err(Error::Limit),
        Err(bridge::Failure::CheckerRejected | bridge::Failure::CertificateRejected) => Ok(6),
        Err(bridge::Failure::Internal) => Ok(7),
    }
}

#[no_mangle]
pub extern "C" fn prove(end: i32, limited: i32, truncated: i32) -> u32 {
    STATE.with_borrow_mut(|s| match solve(s, end, limited != 0, truncated != 0) {
        Ok(status) => status,
        Err(Error::Syntax) => 2,
        Err(Error::Profile) => 3,
        Err(Error::Limit) => 4,
        Err(Error::Ast) => 5,
    })
}

#[no_mangle]
pub extern "C" fn result_ptr() -> *const u8 {
    STATE.with_borrow(|s| s.output.as_ptr())
}
#[no_mangle]
pub extern "C" fn certificate_ptr() -> *const u8 {
    STATE.with_borrow(|s| s.certificate.as_ptr())
}
#[no_mangle]
pub extern "C" fn certificate_len() -> usize {
    STATE.with_borrow(|s| s.certificate.len())
}
#[no_mangle]
pub extern "C" fn result_len() -> usize {
    STATE.with_borrow(|s| s.output.len())
}
