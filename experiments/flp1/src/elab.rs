//! Strict structural lowering. There are no inferred names, places or types.
use crate::ast::{self, error, Kind, Node, Result};
use crate::ir::*;
use lojban_peg_rs::LojbanParser;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

fn digit(s: &str) -> Option<char> {
    Some(match s {
        "no" => '0',
        "pa" => '1',
        "re" => '2',
        "ci" => '3',
        "vo" => '4',
        "mu" => '5',
        "xa" => '6',
        "ze" => '7',
        "bi" => '8',
        "so" => '9',
        _ => return None,
    })
}

fn name(node: &Node, source: &str, nominal: bool) -> Result<Name> {
    let mut children = node.children.iter();
    let base = children
        .next()
        .ok_or_else(|| node.err(Kind::UnsupportedReference, "missing name"))?;
    if !base.children.is_empty()
        || if nominal {
            base.rule != "KOhA"
        } else {
            !matches!(base.rule, "GOhA" | "gismu")
        }
    {
        return Err(node.err(Kind::UnsupportedReference, "unsupported name structure"));
    }
    let mut index = None;
    if let Some(free) = children.next() {
        if free.rule != "free"
            || !(free.shape(&["XI", "number"]) || free.shape(&["XI", "number", "BOI"]))
            || !free.children[0].is_leaf("XI", source, "xi")
            || (free.children.len() == 3 && !free.children[2].is_leaf("BOI", source, "boi"))
        {
            return Err(free.err(
                Kind::UnsupportedReference,
                "only a decimal XI number is supported",
            ));
        }
        let digits = &free.children[1].children;
        if digits.len() > MAX_DIGITS {
            return Err(free.err(Kind::Limit, "subscript digit limit"));
        }
        let s: Option<String> = digits
            .iter()
            .map(|n| {
                if n.rule == "PA" && n.children.is_empty() {
                    digit(n.text(source))
                } else {
                    None
                }
            })
            .collect();
        index = Some(s.ok_or_else(|| {
            free.err(
                Kind::UnsupportedReference,
                "nondecimal or ambiguous XI number",
            )
        })?);
    }
    if children.next().is_some() {
        return Err(node.err(Kind::UnsupportedReference, "extra modifier on name"));
    }
    let key = Name::new(base.text(source), index.as_deref(), node.span.clone())?;
    if nominal != matches!(key.family, Family::Individual | Family::Parameter) {
        return Err(node.err(Kind::Type, "name namespace mismatch"));
    }
    Ok(key)
}

fn terms(node: &Node) -> Result<Vec<&Node>> {
    if node.rule != "terms" {
        return Err(node.err(Kind::Unsupported, "expected terms"));
    }
    node.children
        .iter()
        .map(|t| {
            if t.rule != "term" {
                return Err(t.err(Kind::Unsupported, "unsupported term"));
            }
            t.only("sumti")
        })
        .collect()
}

fn selbri<'a>(node: &'a Node, source: &str) -> Result<(&'a Node, Option<&'a Node>)> {
    let unit = node.only("tanru_unit")?;
    match unit.children.as_slice() {
        [n] if n.rule == "tanru_unit_2" => Ok((n, None)),
        [n, cei, target]
            if n.rule == "tanru_unit_2"
                && target.rule == "tanru_unit_2"
                && cei.is_leaf("CEI", source, "cei") =>
        {
            Ok((n, Some(target)))
        }
        _ => Err(unit.err(
            Kind::Unsupported,
            "tanru, chained CEI or modified selbri not supported",
        )),
    }
}

struct Alias {
    value: Atom,
    ordinal: usize,
    span: Range<usize>,
}
struct History {
    value: Option<F>,
    span: Range<usize>,
}
struct Context<'a> {
    source: &'a str,
    env: &'a Environment,
    params: Vec<(Name, Ty)>,
    bindings: Vec<(Name, Binding)>,
    next_binding: u32,
    aliases: BTreeMap<Name, Alias>,
    history: Vec<History>,
    edges: Vec<(Range<usize>, usize, Range<usize>)>,
}

impl Context<'_> {
    fn symbol(&self, key: &Name, node: &Node) -> Result<Symbol> {
        match key.family {
            Family::Individual | Family::Predicate => self
                .bindings
                .iter()
                .rev()
                .find(|(n, _)| n == key)
                .map(|(_, b)| Symbol::Bound(b.id)),
            Family::Parameter | Family::Primitive => self
                .params
                .iter()
                .position(|(n, _)| n == key)
                .map(Symbol::Param),
            _ => None,
        }
        .ok_or_else(|| node.err(Kind::Unbound, "name lacks explicit binding in this scope"))
    }
    fn ty(&self, symbol: Symbol, node: &Node) -> Result<&Ty> {
        match symbol {
            Symbol::Param(i) => self.params.get(i).map(|(_, t)| t),
            Symbol::Bound(i) => self
                .bindings
                .iter()
                .find(|(_, b)| b.id == i)
                .map(|(_, b)| &b.ty),
        }
        .ok_or_else(|| node.err(Kind::Unbound, "binding escaped scope"))
    }
    fn individual(&self, node: &Node) -> Result<Symbol> {
        let n = node.only("sumti_6")?;
        let key = name(n, self.source, true)?;
        let sym = self.symbol(&key, n)?;
        if !matches!(self.ty(sym, n)?, Ty::Individual(_)) {
            return Err(n.err(Kind::Type, "expected individual"));
        }
        Ok(sym)
    }
    fn atom(
        &self,
        predicate: Symbol,
        inherited: Option<&[Symbol]>,
        explicit: [Option<Symbol>; 2],
        node: &Node,
    ) -> Result<Atom> {
        let Ty::Predicate(domains) = self.ty(predicate, node)? else {
            return Err(node.err(Kind::Type, "expected predicate"));
        };
        if !(1..=2).contains(&domains.len())
            || explicit[domains.len()..].iter().any(Option::is_some)
            || inherited.is_some_and(|v| v.len() != domains.len())
        {
            return Err(node.err(Kind::Type, "place count mismatch"));
        }
        let mut arguments = Vec::new();
        for (i, domain) in domains.iter().enumerate() {
            let sym = explicit[i]
                .or_else(|| inherited.and_then(|v| v.get(i).copied()))
                .ok_or_else(|| node.err(Kind::Type, "unresolved omitted argument"))?;
            if self.ty(sym, node)? != &Ty::Individual(*domain) {
                return Err(node.err(Kind::Type, "argument domain mismatch"));
            }
            arguments.push(sym);
        }
        Ok(Atom {
            predicate,
            arguments,
        })
    }
    fn reference(&mut self, key: &Name, explicit: [Option<Symbol>; 2], node: &Node) -> Result<F> {
        let n = match (key.base.as_str(), key.index.as_deref()) {
            ("go'i", None) => 1,
            ("go'e", None) => 2,
            ("go'i", Some(s)) => s
                .parse::<usize>()
                .map_err(|_| node.err(Kind::Unbound, "history position out of range"))?,
            ("go'a", _) => {
                return Err(node.err(
                    Kind::UnsupportedReference,
                    "ambiguous go'a is never resolved",
                ))
            }
            ("nei" | "no'a", _) => {
                return Err(node.err(
                    Kind::UnsupportedReference,
                    "current/enclosing bridi may be cyclic; no finite meaning in this profile",
                ))
            }
            _ => {
                return Err(node.err(
                    Kind::UnsupportedReference,
                    "unsupported discourse reference",
                ))
            }
        };
        if n == 0 || n > self.history.len() {
            return Err(node.err(Kind::Unbound, "history position out of range"));
        }
        let ordinal = self.history.len() - n;
        let entry = &self.history[ordinal];
        let value = entry
            .value
            .as_ref()
            .ok_or_else(|| {
                node.err(
                    Kind::UnsupportedReference,
                    "antecedent has a sentence-local prenex",
                )
            })?
            .clone();
        self.edges
            .push((node.span.clone(), ordinal, entry.span.clone()));
        match value.as_ref() {
            Formula::Atom(a) => Ok(Arc::new(Formula::Atom(self.atom(
                a.predicate,
                Some(&a.arguments),
                explicit,
                node,
            )?))),
            _ if explicit.iter().all(Option::is_none) => Ok(value),
            _ => Err(node.err(
                Kind::Type,
                "cannot override arguments of compound proposition",
            )),
        }
    }
    fn bind(&mut self, prenex: &Node, mark: usize) -> Result<Vec<(Quantifier, Binding)>> {
        if !prenex.shape(&["terms", "ZOhU"])
            || !prenex.children[1].is_leaf("ZOhU", self.source, "zo'u")
        {
            return Err(prenex.err(Kind::Unsupported, "unsupported prenex"));
        }
        let mut result = Vec::new();
        for sumti in terms(&prenex.children[0])? {
            let [q, n] = sumti.children.as_slice() else {
                return Err(sumti.err(Kind::Unsupported, "explicit quantifier and name required"));
            };
            if q.rule != "quantifier" {
                return Err(q.err(Kind::Unsupported, "explicit quantifier required"));
            }
            let number = q.only("number")?;
            let pa = number.only("PA")?;
            let quant = if pa.is_leaf("PA", self.source, "ro") {
                Quantifier::All
            } else if pa.is_leaf("PA", self.source, "su'o") {
                Quantifier::Exists
            } else {
                return Err(pa.err(Kind::Unsupported, "only ro and su'o quantifiers"));
            };
            let key = match n.rule {
                "selbri" => {
                    let (u, alias) = selbri(n, self.source)?;
                    if alias.is_some() {
                        return Err(n.err(Kind::Unsupported, "CEI in prenex"));
                    }
                    name(u, self.source, false)?
                }
                "sumti_6" => name(n, self.source, true)?,
                _ => return Err(n.err(Kind::Unsupported, "unsupported quantified name")),
            };
            if !matches!(key.family, Family::Individual | Family::Predicate) {
                return Err(n.err(Kind::Type, "not a quantified variable"));
            }
            let ty = self
                .env
                .types
                .get(&key)
                .ok_or_else(|| n.err(Kind::Type, "missing explicit binder type"))?
                .clone();
            if self.bindings[mark..].iter().any(|(k, _)| k == &key) {
                return Err(n.err(
                    Kind::Duplicate,
                    "same-scope requantification is unsupported",
                ));
            }
            if self.next_binding as usize >= MAX_BINDINGS {
                return Err(n.err(Kind::Limit, "binding limit"));
            }
            let b = Binding {
                id: self.next_binding,
                ty,
            };
            self.next_binding += 1;
            self.bindings.push((key, b.clone()));
            result.push((quant, b));
        }
        if result.is_empty() {
            return Err(prenex.err(Kind::Unsupported, "empty prenex"));
        }
        Ok(result)
    }
    fn statement(&mut self, node: &Node, root: bool, mark: usize, depth: usize) -> Result<F> {
        if depth >= MAX_DEPTH {
            return Err(node.err(Kind::Limit, "elaboration depth limit"));
        }
        match node.children.as_slice() {
            [s] if s.rule == "sentence" => self.sentence(s, root, depth + 1),
            [p, s] if p.rule == "prenex" && matches!(s.rule, "statement" | "subsentence") => {
                let old = self.bindings.len();
                let bindings = self.bind(p, mark)?;
                let mut body = self.statement(s, false, mark, depth + 1)?;
                self.bindings.truncate(old);
                for (q, b) in bindings.into_iter().rev() {
                    body = Arc::new(Formula::Quant(q, b, body));
                }
                Ok(body)
            }
            _ => Err(node.err(
                Kind::Unsupported,
                "ambiguous sentence boundary or unsupported prenex scope",
            )),
        }
    }
    fn abstraction(&mut self, node: &Node, depth: usize) -> Result<F> {
        let sumti = node.only("sumti_6")?;
        if !sumti.shape(&["LE", "sumti_tail"])
            || !sumti.children[0].is_leaf("LE", self.source, "lo")
        {
            return Err(sumti.err(Kind::Unsupported, "expected explicit lo du'u abstraction"));
        }
        let (unit, alias) = selbri(sumti.children[1].only("selbri")?, self.source)?;
        if alias.is_some()
            || !unit.shape(&["NU", "subsentence", "KEI"])
            || !unit.children[0].is_leaf("NU", self.source, "du'u")
            || !unit.children[2].is_leaf("KEI", self.source, "kei")
        {
            return Err(unit.err(
                Kind::Unsupported,
                "expected explicitly terminated du'u ... kei",
            ));
        }
        self.statement(&unit.children[1], false, self.bindings.len(), depth + 1)
    }
    fn sentence(&mut self, node: &Node, root: bool, depth: usize) -> Result<F> {
        if depth >= MAX_DEPTH {
            return Err(node.err(Kind::Limit, "elaboration depth limit"));
        }
        let (front, cu, tail) = match node.children.as_slice() {
            [t] if t.rule == "bridi_tail" => (vec![], false, t),
            [f, t] if f.rule == "terms" && t.rule == "bridi_tail" => (terms(f)?, false, t),
            [f, c, t]
                if f.rule == "terms"
                    && t.rule == "bridi_tail"
                    && c.is_leaf("CU", self.source, "cu") =>
            {
                (terms(f)?, true, t)
            }
            _ => return Err(node.err(Kind::Unsupported, "unsupported bridi or modifier")),
        };
        let (sel, back) = match tail.children.as_slice() {
            [s] if s.rule == "selbri" => (s, vec![]),
            [s, t] if s.rule == "selbri" && t.rule == "tail_terms" => (s, terms(t.only("terms")?)?),
            _ => return Err(tail.err(Kind::Unsupported, "unsupported bridi tail")),
        };
        let (head, alias) = selbri(sel, self.source)?;
        // Preserve the existing FLP implication convention, not arbitrary
        // dictionary nibli uses. Both explicit abstractions are required.
        if head.shape(&["gismu"]) && head.children[0].is_leaf("gismu", self.source, "nibli") {
            if !cu || alias.is_some() || front.len() != 1 || back.len() != 1 {
                return Err(node.err(Kind::Unsupported, "noncanonical implication"));
            }
            let a = self.abstraction(front[0], depth)?;
            let b = self.abstraction(back[0], depth)?;
            return Ok(Arc::new(Formula::Arrow(a, b)));
        }
        // Bare du denotes homogeneous identity in this typed profile,
        // never a caller-supplied predicate. Require both named places.
        if head.shape(&["GOhA"]) && head.children[0].is_leaf("GOhA", self.source, "du") {
            if !cu || alias.is_some() || front.len() != 1 || back.len() != 1 {
                return Err(node.err(Kind::Unsupported, "expected x cu du y"));
            }
            let a = self.individual(front[0])?;
            let b = self.individual(back[0])?;
            if self.ty(a, node)? != self.ty(b, node)? {
                return Err(node.err(Kind::Type, "equality domain mismatch"));
            }
            return Ok(Arc::new(Formula::Equality(a, b)));
        }
        if front.len() > 1 || back.len() > 1 {
            return Err(node.err(Kind::Type, "only explicit x1 and x2 places supported"));
        }
        let explicit = [
            front.first().map(|n| self.individual(n)).transpose()?,
            back.first().map(|n| self.individual(n)).transpose()?,
        ];
        let key = name(head, self.source, false)?;
        let f = match key.family {
            Family::Primitive | Family::Predicate => Arc::new(Formula::Atom(self.atom(
                self.symbol(&key, head)?,
                None,
                explicit,
                node,
            )?)),
            Family::Alias => {
                let a = self
                    .aliases
                    .get(&key)
                    .ok_or_else(|| head.err(Kind::Unbound, "unassigned alias"))?;
                let atom =
                    self.atom(a.value.predicate, Some(&a.value.arguments), explicit, node)?;
                self.edges
                    .push((head.span.clone(), a.ordinal, a.span.clone()));
                Arc::new(Formula::Atom(atom))
            }
            Family::Reference => self.reference(&key, explicit, head)?,
            _ => return Err(head.err(Kind::Type, "not a predicate")),
        };
        if let Some(target) = alias {
            if !root || !self.bindings.is_empty() {
                return Err(target.err(
                    Kind::UnsupportedReference,
                    "CEI definitions require document root scope",
                ));
            }
            let key = name(target, self.source, false)?;
            if key.family != Family::Alias {
                return Err(target.err(Kind::Type, "CEI target must be broda-series alias"));
            }
            if self.aliases.contains_key(&key) {
                return Err(target.err(Kind::Duplicate, "same-scope alias redefinition"));
            }
            if self.aliases.len() >= MAX_BINDINGS {
                return Err(target.err(Kind::Limit, "alias limit"));
            }
            let Formula::Atom(value) = f.as_ref() else {
                return Err(target.err(
                    Kind::UnsupportedReference,
                    "compound CEI meaning not supported",
                ));
            };
            self.aliases.insert(
                key,
                Alias {
                    value: value.clone(),
                    ordinal: self.history.len(),
                    span: target.span.clone(),
                },
            );
        }
        Ok(f)
    }
}

pub fn elaborate(parser: &mut LojbanParser, source: &str, env: &Environment) -> Result<Document> {
    let tree = ast::parse(parser, source)?;
    let paragraph = tree.only("paragraphs")?.only("paragraph")?;
    let revision = Arc::new(Revision {
        source: source.to_owned(),
        environment: env.clone(),
    });
    let mut context = Context {
        source,
        env,
        params: env.parameters(),
        bindings: vec![],
        next_binding: 0,
        aliases: BTreeMap::new(),
        history: vec![],
        edges: vec![],
    };
    let mut statements = Vec::new();
    for (i, n) in paragraph.children.iter().enumerate() {
        if i % 2 == 1 {
            if !n.is_leaf("I", source, "i") {
                return Err(n.err(
                    Kind::Unsupported,
                    "only bare .i document separator supported",
                ));
            }
            continue;
        }
        if n.rule != "statement" {
            return Err(n.err(Kind::Unsupported, "only explicit main statements supported"));
        }
        if statements.len() >= MAX_STATEMENTS {
            return Err(n.err(Kind::Limit, "statement limit"));
        }
        let ordinal = statements.len();
        let f = context.statement(n, true, 0, 0)?;
        let has_prenex = n.children.first().is_some_and(|c| c.rule == "prenex");
        let id = |ordinal| StatementId {
            revision: revision.clone(),
            ordinal,
        };
        let edges = std::mem::take(&mut context.edges);
        let dependencies = edges
            .iter()
            .map(|(_, i, _)| *i)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(id)
            .collect();
        let references = edges
            .into_iter()
            .map(|(span, i, target_span)| ReferenceEdge {
                span,
                target: id(i),
                target_span,
            })
            .collect();
        statements.push(Statement {
            id: id(ordinal),
            span: n.span.clone(),
            formula: f.clone(),
            dependencies,
            references,
        });
        context.history.push(History {
            value: (!has_prenex).then_some(f),
            span: n.span.clone(),
        });
        if !context.bindings.is_empty() {
            return Err(error(
                Kind::Ast,
                n.span.clone(),
                "unbalanced elaboration scope",
            ));
        }
    }
    if statements.is_empty() || paragraph.children.len() % 2 != 1 {
        return Err(paragraph.err(Kind::Unsupported, "incomplete document"));
    }
    Ok(Document {
        revision,
        statements,
    })
}
