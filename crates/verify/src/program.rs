//! Lower only total, pure expressions. Source identifiers are never Lean code.
//! Names resolve to indexed locals or statically known, acyclic functions.
use crate::guard;
use std::collections::{BTreeMap, BTreeSet};
use tsc_syntax::{parse_source_file, NodeArena, NodeId, ParseOptions, SyntaxKind as K};
use tsc_types::NodeFlags;
mod array;
mod callable;
mod conditional;
pub(crate) use conditional::binder as inferred_element;
mod countdown;
pub(super) mod declarations;
mod flow;
mod generics;
pub(crate) use generics::{builtin as builtin_type, parameters as type_parameters};
mod index;
mod iteration;
mod methods;
mod numeral;
mod optional;
mod records;
mod search;
mod slice;
pub(crate) mod stateful;
mod template_keys;
mod text_concat;
mod text_search;
mod text_unit;
mod tokens;
mod tuple;
mod unions;
pub use iteration::{Element, Loop};
use records::Record;
pub use unions::{tag_terms, tags};
use unions::{union_mask, NULL, UNDEFINED};

type Result<T> = std::result::Result<T, String>;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Sort {
    Big,
    Bool,
    Text,
    Number,
    Union(u8),
    Labels(usize),
    Record(usize),
    Array(Element),
}

impl Sort {
    fn runtime(self) -> Self {
        match self {
            Self::Labels(_) => Self::Text,
            other => other,
        }
    }
    fn parse(a: &NodeArena, id: NodeId) -> Result<Self> {
        match a.node(id).kind {
            K::BigIntKeyword => Ok(Self::Big),
            K::BooleanKeyword => Ok(Self::Bool),
            K::StringKeyword => Ok(Self::Text),
            K::NumberKeyword => Ok(Self::Number),
            K::UnionType | K::UndefinedKeyword | K::SymbolKeyword | K::LiteralType => {
                Ok(Self::Union(union_mask(a, id)?))
            }
            K::ParenthesizedType => Self::parse(
                a,
                required(required(a.node(id).as_parenthesized_type())?.r#type)?,
            ),
            k => Err(format!(
                "unsupported type {k:?}, expected bigint, number, boolean or string"
            )),
        }
    }
    pub fn lean(self) -> String {
        match self {
            Self::Record(id) => return format!("Record{id}"),
            Self::Array(e) => return format!("List ({})", e.sort().lean()),
            Self::Big => "Int",
            Self::Bool => "Bool",
            Self::Text | Self::Labels(_) => "List UInt16",
            Self::Number => "JSNumber",
            Self::Union(_) => "Value",
        }
        .into()
    }
}

#[derive(Default)]
struct Domains {
    records: Vec<Record>,
    aliases: BTreeMap<&'static str, Sort>,
    templates: BTreeMap<&'static str, generics::Template>,
    functions: BTreeMap<&'static str, callable::Shape>,
    callables: BTreeMap<&'static str, callable::Shape>,
    tuples: BTreeMap<&'static str, tuple::Layout>,
    labels: Vec<Vec<Vec<u16>>>,
}

fn string_literals(a: &NodeArena, id: NodeId, out: &mut BTreeSet<Vec<u16>>) -> Option<()> {
    let n = a.node(id);
    if let Some(paren) = n.as_parenthesized_type() {
        string_literals(a, paren.r#type?, out)?;
    } else if let Some(u) = n.as_union_type() {
        for &item in a.node_array(u.types?).nodes {
            string_literals(a, item, out)?;
        }
    } else {
        let value = a.node(n.as_literal_type()?.literal?);
        let text = value
            .as_string_literal()
            .map(|l| l.text)
            .or_else(|| value.as_no_substitution_template_literal().map(|l| l.text))?;
        out.insert(a.text_js(text).to_utf16());
    }
    Some(())
}

impl Domains {
    fn label_sort(&mut self, values: BTreeSet<Vec<u16>>) -> Result<Sort> {
        if values.is_empty() {
            return Err("expected a nonempty domain of string literals".into());
        }
        let labels: Vec<_> = values.into_iter().collect();
        let index = self
            .labels
            .iter()
            .position(|known| known == &labels)
            .unwrap_or_else(|| {
                self.labels.push(labels);
                self.labels.len() - 1
            });
        Ok(Sort::Labels(index))
    }

    fn record_sort(&mut self, record: Record) -> Sort {
        let index = self
            .records
            .iter()
            .position(|known| known == &record)
            .unwrap_or_else(|| {
                self.records.push(record);
                self.records.len() - 1
            });
        Sort::Record(index)
    }

    fn resolve(&mut self, a: &NodeArena, id: NodeId) -> Result<Sort> {
        self.resolve_with(a, id, &generics::Bindings::new())
    }

    fn resolve_with(
        &mut self,
        a: &NodeArena,
        id: NodeId,
        slots: &generics::Bindings,
    ) -> Result<Sort> {
        if let Some(paren) = a.node(id).as_parenthesized_type() {
            return self.resolve_with(a, required(paren.r#type)?, slots);
        }
        if a.node(id).kind == K::ConditionalType {
            return self.element_condition(a, id, slots);
        }
        if a.node(id).kind == K::TemplateLiteralType {
            return self.template_keys(a, id, slots);
        }
        if slots.is_empty() {
            if let Some(sort) = self.projection(a, id, false)? {
                return Ok(sort);
            }
        }
        if let Some(access) = a.node(id).as_indexed_access_type() {
            if let Some(base) = a.node(required(access.object_type)?).as_type_reference() {
                let name = ident(a, base.type_name)?;
                if base.type_arguments.is_none() && !slots.contains_key(name) {
                    if let Some(layout) = self.tuples.get(name) {
                        return layout.project(a, required(access.index_type)?);
                    }
                }
            }
            let object = self.resolve_with(a, required(access.object_type)?, slots)?;
            let index = self.resolve_with(a, required(access.index_type)?, slots)?;
            return self.indexed(object, index);
        }
        if let Some(op) = a.node(id).as_type_operator() {
            if op.operator == K::KeyOfKeyword {
                let object = self.resolve_with(a, required(op.r#type)?, slots)?;
                return self.keys_of(object);
            }
            if op.operator != K::ReadonlyKeyword {
                return Err("unsupported type operator".into());
            }
            let array = required(a.node(required(op.r#type)?).as_array_type())?;
            let ty = self.resolve_with(a, required(array.element_type)?, slots)?;
            return Ok(Sort::Array(Element::from_sort(ty)?));
        }
        if a.node(id).kind == K::MappedType {
            return self.mapped(a, id, slots);
        }
        if let Some(record) = Record::parse(a, id, self, slots)? {
            return Ok(self.record_sort(record));
        }
        if let Some(r) = a.node(id).as_type_reference() {
            let name = ident(a, r.type_name)?;
            if let Some(args) = r.type_arguments {
                if !slots.is_empty() {
                    return Err("nested type application is unsupported".into());
                }
                return self.apply(a, name, args);
            }
            return slots
                .get(name)
                .or_else(|| self.aliases.get(name))
                .copied()
                .ok_or_else(|| format!("unknown alias {name}"));
        }
        let mut labels = BTreeSet::new();
        if string_literals(a, id, &mut labels).is_some() && !labels.is_empty() {
            return self.label_sort(labels);
        }
        if !slots.is_empty() && a.node(id).kind == K::UnionType {
            return Ok(Sort::Union(unions::mask_with(a, id, slots)?));
        }
        Sort::parse(a, id)
    }
}

pub enum Obligation {
    Guard(usize),
    Function {
        implementation: usize,
        contract: usize,
        params: Vec<Sort>,
        result: Sort,
    },
}

pub struct Program {
    /// Human-readable source locations. Never inserted into Lean code.
    pub locations: BTreeMap<usize, String>,
    pub manifest: Vec<String>,
    /// Candidate value exports. The JavaScript certificates recheck each name.
    pub exports: BTreeSet<String>,
    pub order: Vec<usize>,
    pub edges: Vec<(usize, usize)>,
    pub folds: BTreeMap<usize, Sort>,
    pub operational_loops: BTreeMap<usize, Loop>,
    pub recursive: BTreeSet<usize>,
    /// Transitive dependencies in the acyclic part of the call graph.
    pub callees: BTreeMap<usize, BTreeSet<usize>>,
    pub records: Vec<Record>,
    pub record_proofs: Vec<String>,
    pub labels: Vec<Vec<Vec<u16>>>,
    pub definitions: String,
    pub claims: Vec<(String, Obligation)>,
    /// Decimal magnitudes and the declarations which mention them.
    pub literals: BTreeMap<String, BTreeSet<usize>>,
    pub strings: BTreeSet<Vec<u16>>,
    pub quoted: Vec<Vec<u16>>,
    pub integers: Vec<String>,
    pub numerals: Vec<(Vec<u8>, i64)>,
    pub numbers: BTreeSet<i64>,
}

struct Signature {
    index: usize,
    params: Vec<(&'static str, Sort)>,
    result: Sort,
    body: NodeId,
    spec: bool,
}

fn required<T>(item: Option<T>) -> Result<T> {
    item.ok_or_else(|| "missing or unsupported syntax".into())
}

pub(super) fn ident(a: &NodeArena, id: Option<NodeId>) -> Result<&'static str> {
    let name = required(a.node(required(id)?).as_identifier())?.text();
    if name == "this" || name == "arguments" || name == "eval" {
        return Err(format!("unsupported binding {name}"));
    }
    Ok(name)
}

fn required_parameter(a: &NodeArena, id: NodeId) -> Result<(&'static str, NodeId)> {
    let p = required(a.node(id).as_parameter())?;
    if p.modifiers.is_some()
        || p.question_token.is_some()
        || p.dot_dot_dot_token.is_some()
        || p.initializer.is_some()
    {
        return Err("parameters must be required and have no defaults".into());
    }
    Ok((ident(a, p.name)?, required(p.r#type)?))
}

fn signature(
    a: &NodeArena,
    f: &declarations::Function,
    spec: bool,
    domains: &mut Domains,
) -> Result<Signature> {
    let mut params = Vec::new();
    for &arg in a.node_array(f.params).nodes {
        let (name, ty) = required_parameter(a, arg)?;
        if params.iter().any(|&(s, _)| s == name) {
            return Err(format!("duplicate parameter {name}"));
        }
        params.push((name, domains.resolve(a, ty)?));
    }
    let result = domains.resolve(a, f.result)?;
    Ok(Signature {
        index: f.index,
        params,
        result,
        body: f.body,
        spec,
    })
}

#[derive(Clone)]
struct Term(Sort, String);

impl Term {
    fn ret(sort: Sort, value: String) -> Self {
        Self(sort, format!("(Term.ret {value})"))
    }
    // Evaluate the discarded operand before the result so its failure
    // takes precedence, even when the result is a constant.
    fn then(self, next: Self) -> Self {
        Self(
            next.0,
            format!("(Term.bind {} (fun _ => {}))", self.1, next.1),
        )
    }

    // Plain binary expressions and compound updates of local accumulators
    // share exactly the same operations and type checks.
    fn step(self, up: bool) -> Result<Self> {
        let operation = match (self.0, up) {
            (Sort::Big, true) => "a + 1",
            (Sort::Big, false) => "a - 1",
            (Sort::Number, true) => "JSNumber.add a (JSNumber.fromBig 1)",
            (Sort::Number, false) => "JSNumber.sub a (JSNumber.fromBig 1)",
            _ => return Err("expected a bigint or number update".into()),
        };
        Ok(Self(
            self.0,
            format!("(Term.unary {} (fun a => {operation}))", self.1),
        ))
    }

    fn binary(self, token: K, r: Self) -> Result<Self> {
        use Sort::{Big, Bool, Number, Text};
        let l = self;
        if matches!(l.0, Sort::Record(_) | Sort::Array(_))
            || matches!(r.0, Sort::Record(_) | Sort::Array(_))
        {
            return Err("unsupported operator on records".into());
        }
        if matches!(l.0, Sort::Union(_)) || matches!(r.0, Sort::Union(_)) {
            let op = match token {
                K::EqualsEqualsEqualsToken => "Value.same",
                K::ExclamationEqualsEqualsToken => "(fun a b => !(Value.same a b))",
                _ => return Err("unsupported operator on union values".into()),
            };
            return Ok(Term(
                Bool,
                format!("(Term.binary {} {} {op})", l.boxed()?, r.boxed()?),
            ));
        }
        let sort = l.0;
        let x = l.1;
        let y = r.expect(sort)?;
        let (ret, body) = match (token, sort) {
            (K::SlashToken | K::PercentToken, Big) => {
                let op = if token == K::SlashToken {
                    "quot"
                } else {
                    "rem"
                };
                return Ok(Term(
                    Big,
                    format!("(Term.withDivisor {x} {y} BigDivision.{op})"),
                ));
            }
            (K::PlusToken, Text) => {
                return Ok(Term(Text, format!("(Term.concatText {x} {y})")));
            }
            (K::PlusToken, Big) => (Big, "a + b"),
            (K::MinusToken, Big) => (Big, "a - b"),
            (K::AsteriskToken, Big) => (Big, "a * b"),
            (K::AmpersandToken, Big) => (Big, "JSBigInt.band a b"),
            (K::BarToken, Big) => (Big, "JSBigInt.bor a b"),
            (K::CaretToken, Big) => (Big, "JSBigInt.bxor a b"),
            (K::LessThanLessThanToken, Big) => return Ok(Term(Big, format!("(Term.shl {x} {y})"))),
            (K::GreaterThanGreaterThanToken, Big) => {
                return Ok(Term(Big, format!("(Term.shr {x} {y})")))
            }
            (K::AsteriskAsteriskToken, Big) => {
                return Ok(Term(Big, format!("(Term.power {x} {y})")))
            }
            (K::AmpersandToken, Number) => (Number, "JSNumber.bitAnd a b"),
            (K::BarToken, Number) => (Number, "JSNumber.bitOr a b"),
            (K::CaretToken, Number) => (Number, "JSNumber.bitXor a b"),
            (K::LessThanLessThanToken, Number) => (Number, "JSNumber.shl a b"),
            (K::GreaterThanGreaterThanToken, Number) => (Number, "JSNumber.shr a b"),
            (K::GreaterThanGreaterThanGreaterThanToken, Number) => (Number, "JSNumber.ushr a b"),
            (K::PlusToken, Number) => (Number, "JSNumber.add a b"),
            (K::MinusToken, Number) => (Number, "JSNumber.sub a b"),
            (K::AsteriskToken, Number) => (Number, "JSNumber.mul a b"),
            (K::SlashToken, Number) => (Number, "JSNumber.div a b"),
            (K::PercentToken, Number) => (Number, "JSNumber.rem a b"),
            (K::LessThanToken, Big | Text) => (Bool, "decide (a < b)"),
            (K::GreaterThanToken, Big | Text) => (Bool, "decide (a > b)"),
            (K::LessThanEqualsToken, Big | Text) => (Bool, "decide (a <= b)"),
            (K::GreaterThanEqualsToken, Big | Text) => (Bool, "decide (a >= b)"),
            (K::EqualsEqualsEqualsToken, Number) => (Bool, "JSNumber.eq a b"),
            (K::ExclamationEqualsEqualsToken, Number) => (Bool, "!(JSNumber.eq a b)"),
            (K::LessThanToken, Number) => (Bool, "JSNumber.lt a b"),
            (K::GreaterThanToken, Number) => (Bool, "JSNumber.lt b a"),
            (K::LessThanEqualsToken, Number) => (Bool, "JSNumber.le a b"),
            (K::GreaterThanEqualsToken, Number) => (Bool, "JSNumber.le b a"),
            (K::EqualsEqualsEqualsToken, _) => (Bool, "a == b"),
            (K::ExclamationEqualsEqualsToken, _) => (Bool, "a != b"),
            _ => return Err(format!("unsupported {sort:?} operator {token:?}")),
        };
        Ok(Term(
            ret,
            format!("(Term.binary {x} {y} (fun a b => {body}))"),
        ))
    }

    fn expect(self, sort: Sort) -> Result<String> {
        if self.0 != sort {
            return Err(format!("expected {sort:?}, found {:?}", self.0));
        }
        Ok(self.1)
    }
}

struct LocalDecl {
    name: &'static str,
    writable: bool,
    annotation: Option<NodeId>,
    init: NodeId,
}

struct NumericStep {
    target: &'static str,
    old: Term,
    update: Term,
    postfix: bool,
}

#[derive(Clone, Default)]
struct Locals {
    // Only the exact receiver and index are available inside a counted loop.
    current: Option<(&'static str, &'static str, Element)>,
    values: BTreeMap<&'static str, Term>,
    writable: BTreeMap<&'static str, Sort>,
    candidates: BTreeMap<&'static str, Vec<usize>>,
}

impl Locals {
    fn new() -> Self {
        Self::default()
    }

    fn writable_sort(&self, name: &str) -> Result<Sort> {
        let state = *self
            .writable
            .get(name)
            .ok_or_else(|| format!("{name}: expected an initialized let binding"))?;
        if self.values.get(name).map(|v| v.0) != Some(state) {
            return Err(format!("{name}: cannot write a narrowed local"));
        }
        Ok(state)
    }

    fn insert(&mut self, name: &'static str, term: Term) {
        if self
            .current
            .is_some_and(|(xs, i, _)| name == xs || name == i)
        {
            self.current = None;
        }
        self.candidates.remove(name);
        self.values.insert(name, term);
    }
}

impl<const N: usize> From<[(&'static str, Term); N]> for Locals {
    fn from(items: [(&'static str, Term); N]) -> Self {
        Self {
            values: BTreeMap::from(items),
            ..Self::default()
        }
    }
}

impl std::ops::Deref for Locals {
    type Target = BTreeMap<&'static str, Term>;
    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

// A counted loop can use the simpler prefix rule when its counter occurs
// only in direct reads of the current element. Record actual value reads,
// including conversions and checked access to a second array.
struct Position {
    local: String,
    read: bool,
}

impl Position {
    fn term(local: &str) -> Term {
        Term::ret(
            Sort::Number,
            format!("(JSNumber.fromBig (Int.ofNat {local}))"),
        )
    }

    fn new(local: String) -> Self {
        Self { local, read: false }
    }
}

struct Lower<'a> {
    positions: BTreeMap<&'static str, Position>,
    recursive: Option<(usize, &'static str)>,
    labels: &'a [Vec<Vec<u16>>],
    annotations: &'a BTreeMap<NodeId, Sort>,
    records: &'a [Record],
    casts: &'a mut BTreeMap<(usize, usize), records::Conversion>,
    a: &'a NodeArena,
    signatures: &'a BTreeMap<&'static str, Signature>,
    guards: &'a BTreeMap<&'static str, usize>,
    guard_targets: &'a BTreeMap<usize, u8>,
    declaration: usize,
    literals: &'a mut BTreeMap<String, BTreeSet<usize>>,
    strings: &'a mut BTreeSet<Vec<u16>>,
    tokens: &'a tokens::Tokens,
    numbers: &'a mut BTreeSet<i64>,
    calls: BTreeSet<usize>,
    spec: bool,
}

fn builtin_name(name: &str) -> bool {
    matches!(
        name,
        "BigInt" | "Number" | "Boolean" | "Math" | "Object" | "undefined"
    )
}

impl Lower<'_> {
    fn position(&mut self, name: &str) -> Option<&str> {
        let binding = self.positions.get_mut(name)?;
        binding.read = true;
        Some(&binding.local)
    }

    fn unshadowed(&self, env: &Locals, name: &str) -> bool {
        !env.contains_key(name)
            && !self.signatures.contains_key(name)
            && !self.guards.contains_key(name)
    }

    fn expr(&mut self, id: Option<NodeId>, env: &Locals) -> Result<Term> {
        let a = self.a;
        let n = a.node(required(id)?);
        if NodeFlags::from_bits(n.flags).contains(NodeFlags::OPTIONAL_CHAIN) {
            return self.optional_chain(required(id)?, env);
        }
        use Sort::{Big, Bool, Number, Text};
        match n.kind {
            K::ArrayLiteralExpression => self.array(required(id)?, env, None),
            K::ElementAccessExpression => self.access(required(id)?, env),
            K::PropertyAccessExpression => {
                let e = required(n.as_property_access_expression())?;
                if e.question_dot_token.is_some() {
                    return Err("optional access is unsupported".into());
                }
                let obj = self.expr(e.expression, env)?;
                if ident(a, e.name)? == "length" && matches!(obj.0, Sort::Array(_) | Text) {
                    return Ok(Term(
                        Number,
                        format!(
                            "(Term.unary {} (fun xs => JSNumber.fromBig (Int.ofNat xs.length)))",
                            obj.1
                        ),
                    ));
                }
                let Sort::Record(id) = obj.0 else {
                    return Err("expected a record".into());
                };
                let name = ident(a, e.name)?;
                let record = &self.records[id];
                let (index, sort) = record.property(name)?;
                let value = Term(sort, format!("(Term.bind {} read{id}_{index})", obj.1));
                Ok(record.narrow_field(env, a, e.expression, name, value))
            }
            K::Identifier => {
                let name = ident(a, id)?;
                if let Some(local) = self.position(name) {
                    return Ok(Position::term(local));
                }
                if name == "undefined" && self.unshadowed(env, name) {
                    return Ok(Term::ret(Sort::Union(UNDEFINED), "Value.undef".into()));
                }
                env.get(name)
                    .cloned()
                    .ok_or_else(|| format!("unbound value {name}"))
            }
            K::NullKeyword => Ok(Term::ret(Sort::Union(NULL), "Value.null".into())),
            K::StringLiteral | K::NoSubstitutionTemplateLiteral => {
                Ok(Term::ret(Text, self.quoted(required(id)?)?))
            }
            K::TemplateExpression => self.template(required(id)?, env, false),
            K::TaggedTemplateExpression => {
                // Token collection has checked the tag and the binding of String.
                let tag = required(n.as_tagged_template_expression())?;
                let literal = required(tag.template)?;
                if a.node(literal).kind == K::NoSubstitutionTemplateLiteral {
                    return Ok(Term::ret(Text, self.quoted(literal)?));
                }
                self.template(literal, env, true)
            }
            K::NumericLiteral => self.number(required(id)?),
            K::BigIntLiteral => Ok(Term::ret(Big, self.big_literal(required(id)?)?)),
            K::TrueKeyword | K::FalseKeyword => {
                Ok(Term::ret(Bool, (n.kind == K::TrueKeyword).to_string()))
            }
            // Type-only operators do not convert a value, suppress a fault,
            // or narrow the quantified domain. Preserve the operand's sort.
            K::NonNullExpression => {
                self.expr(required(n.as_non_null_expression())?.expression, env)
            }
            K::AsExpression | K::SatisfiesExpression | K::TypeAssertionExpression => {
                let (value, ty) = match n.kind {
                    K::AsExpression => {
                        let e = required(n.as_as_expression())?;
                        (e.expression, e.r#type)
                    }
                    K::SatisfiesExpression => {
                        let e = required(n.as_satisfies_expression())?;
                        (e.expression, e.r#type)
                    }
                    _ => {
                        let e = required(n.as_type_assertion_expression())?;
                        (e.expression, e.r#type)
                    }
                };
                let ty = a.node(required(ty)?);
                let is_const = ty.as_type_reference().is_some_and(|t| {
                    t.type_arguments.is_none() && ident(a, t.type_name) == Ok("const")
                });
                if !is_const
                    && !matches!(
                        ty.kind,
                        K::BigIntKeyword
                            | K::BooleanKeyword
                            | K::NumberKeyword
                            | K::StringKeyword
                            | K::ObjectKeyword
                            | K::UndefinedKeyword
                            | K::UnknownKeyword
                            | K::NeverKeyword
                            | K::AnyKeyword
                    )
                {
                    return Err("expected a simple type assertion".into());
                }
                self.expr(value, env)
            }
            K::ParenthesizedExpression => {
                self.expr(required(n.as_parenthesized_expression())?.expression, env)
            }
            K::VoidExpression => {
                let operand = self.expr(required(n.as_void_expression())?.expression, env)?;
                Ok(operand.then(Term::ret(Sort::Union(UNDEFINED), "Value.undef".into())))
            }
            K::PrefixUnaryExpression => {
                let op = required(n.as_prefix_unary_expression())?;
                let x = self.expr(op.operand, env)?;
                if op.operator == K::ExclamationToken {
                    return Ok(Term(
                        Bool,
                        format!("(Term.unary {} Bool.not)", x.condition()?),
                    ));
                }
                let f = match (op.operator, x.0) {
                    (K::PlusToken, Number) => return Ok(x),
                    (K::MinusToken, Number) => "JSNumber.neg",
                    (K::MinusToken, Big) => "Int.neg",
                    (K::TildeToken, Number) => "JSNumber.bitNot",
                    (K::TildeToken, Big) => "JSBigInt.complement",
                    _ => return Err(format!("unsupported unary operator {:?}", op.operator)),
                };
                Ok(Term(x.0, format!("(Term.unary {} {f})", x.1)))
            }
            K::BinaryExpression => {
                let e = required(n.as_binary_expression())?;
                let token = a.node(required(e.operator_token)?).kind;
                if token == K::CommaToken {
                    return Ok(self.expr(e.left, env)?.then(self.expr(e.right, env)?));
                }
                if let Some(test) = self.length_test(e.left, token, e.right, env)? {
                    return Ok(test);
                }
                if let Some(cmp) = guard::comparison(
                    a,
                    required(e.left)?,
                    token,
                    required(e.right)?,
                    self.unshadowed(env, "undefined"),
                ) {
                    let arg = self.expr(Some(cmp.operand), env)?.boxed()?;
                    let test = match cmp.test {
                        guard::Test::TypeOf(tag) => format!("decide (typeOf x.tag = Guard.{tag})"),
                        guard::Test::Null => "Value.same x Value.null".into(),
                        guard::Test::Undefined => "Value.same x Value.undef".into(),
                        guard::Test::Nullish => "Value.nullish x".into(),
                    };
                    let test = if cmp.equal {
                        test
                    } else {
                        format!("!({test})")
                    };
                    return Ok(Term(Bool, format!("(Term.unary {arg} (fun x => {test}))")));
                }
                let l = self.expr(e.left, env)?;
                if matches!(token, K::AmpersandAmpersandToken | K::BarBarToken) {
                    let and = token == K::AmpersandAmpersandToken;
                    let right = self.refine(e.left, env, and);
                    return l.logical(and, self.expr(e.right, &right)?);
                }
                let r = self.expr(e.right, env)?;
                if token == K::QuestionQuestionToken {
                    return l.coalesce(r);
                }
                l.binary(token, r)
            }
            K::ConditionalExpression => {
                let e = required(n.as_conditional_expression())?;
                let cond = self.expr(e.condition, env)?.condition()?;
                let yes = self.expr(e.when_true, &self.refine(e.condition, env, true))?;
                let no = self.expr(e.when_false, &self.refine(e.condition, env, false))?;
                Term::branch(cond, yes, no)
            }
            K::CallExpression => {
                let e = required(n.as_call_expression())?;
                if a.node(required(e.expression)?).kind == K::PropertyAccessExpression {
                    return self.method(required(id)?, env);
                }
                let name = ident(a, e.expression)?;
                if matches!(name, "BigInt" | "Number" | "Boolean")
                    && self.unshadowed(env, name)
                    && e.question_dot_token.is_none()
                    && e.type_arguments.is_none()
                {
                    let &[arg] = a.node_array(required(e.arguments)?).nodes else {
                        return Err(format!("{name} requires one argument"));
                    };
                    if name == "Boolean" {
                        return Ok(Term(Bool, self.expr(Some(arg), env)?.condition()?));
                    }
                    return self.convert(name, arg, env);
                }
                if e.question_dot_token.is_some()
                    || e.type_arguments.is_some()
                    || env.contains_key(name)
                    || self.spec
                {
                    return Err(format!(
                        "unsupported call to {name} (contracts must be independent)"
                    ));
                }
                let args = a.node_array(required(e.arguments)?).nodes;
                if let Some(index) = self.guards.get(name) {
                    self.calls.insert(*index);
                    let &[arg] = args else {
                        return Err("expected one guard argument".into());
                    };
                    let value = self.expr(Some(arg), env)?.boxed()?;
                    return Ok(Term(
                        Bool,
                        format!("(Term.unary {value} (fun x => eval x.tag pred{index}.body))"),
                    ));
                }
                let target = self
                    .signatures
                    .get(name)
                    .ok_or_else(|| format!("unknown function {name}"))?;
                if target.spec || args.len() != target.params.len() {
                    return Err(format!("invalid call to {name}"));
                }
                if let Some((index, param)) = self.recursive {
                    if target.index == index {
                        return countdown::previous(a, args, param);
                    }
                }
                self.calls.insert(target.index);
                // Bind every argument in JS order, even if the callee ignores it.
                let mut call = String::new();
                let mut bindings = String::new();
                for (j, (&arg, &(_, sort))) in args.iter().zip(&target.params).enumerate() {
                    let term = self.targeted(Some(arg), env, sort.runtime())?;
                    let term = match sort {
                        Sort::Labels(id) => {
                            format!("(Term.restrictText {:?} {term})", self.labels[id])
                        }
                        _ => term,
                    };
                    bindings.push_str(&format!("(Term.bind {term} (fun arg{j} => "));
                    call.push_str(&format!(" arg{j}"));
                }
                Ok(Term(
                    target.result.runtime(),
                    format!(
                        "{bindings}(src{}{call}){}",
                        target.index,
                        "))".repeat(args.len())
                    ),
                ))
            }
            k => Err(format!("unsupported expression {k:?}")),
        }
    }
    fn restrict_labels(&self, sort: Sort, value: String) -> String {
        match sort {
            Sort::Labels(id) => format!("(Term.restrictText {:?} {value})", self.labels[id]),
            _ => value,
        }
    }

    fn local_decl(&self, id: NodeId, env: &Locals, allow_let: bool) -> Result<LocalDecl> {
        let a = self.a;
        let v = required(a.node(id).as_variable_statement())?;
        let decl = a.node(required(v.declaration_list)?);
        let flags = decl.flags & NodeFlags::BLOCK_SCOPED.bits();
        let writable = flags == NodeFlags::LET.bits();
        if v.modifiers.is_some() || (flags != NodeFlags::CONST.bits() && !(allow_let && writable)) {
            return Err("expected an initialized block-scoped binding".into());
        }
        let list = required(decl.as_variable_declaration_list())?;
        let &[item] = a.node_array(required(list.declarations)?).nodes else {
            return Err("declare one local per statement".into());
        };
        let item = required(a.node(item).as_variable_declaration())?;
        let name = ident(a, item.name)?;
        if self.signatures.contains_key(name)
            || self.guards.contains_key(name)
            || env.contains_key(name)
            || env
                .current
                .is_some_and(|(array, index, _)| name == array || name == index)
            || builtin_name(name)
            || item.exclamation_token.is_some()
        {
            return Err(format!("unsupported shadowing or assertion on {name}"));
        }
        Ok(LocalDecl {
            name,
            writable,
            annotation: item.r#type,
            init: required(item.initializer)?,
        })
    }

    fn local_init(&mut self, decl: &LocalDecl, env: &Locals) -> Result<Term> {
        let init = if let Some(ty) = decl.annotation {
            let sort = *required(self.annotations.get(&ty))?;
            let value = self.targeted(Some(decl.init), env, sort.runtime())?;
            Term(sort.runtime(), self.restrict_labels(sort, value))
        } else {
            self.expr(Some(decl.init), env)?
        };
        if decl.writable && matches!(init.0, Sort::Record(_) | Sort::Array(_)) {
            return Err("expected a primitive local value".into());
        }
        Ok(init)
    }

    fn numeric_step(&self, id: NodeId, env: &Locals) -> Result<Option<NumericStep>> {
        let Some((target, up)) = iteration::step_operand(self.a, id)? else {
            return Ok(None);
        };
        env.writable_sort(target)?;
        let old = env[target].clone();
        let update = old.clone().step(up)?;
        Ok(Some(NumericStep {
            target,
            old,
            update,
            postfix: self.a.node(id).as_postfix_unary_expression().is_some(),
        }))
    }

    fn capture_step(
        &mut self,
        decl: LocalDecl,
        step: NumericStep,
        rest: &[NodeId],
        env: &Locals,
        result: Sort,
    ) -> Result<String> {
        let sort = step.update.0;
        if let Some(ty) = decl.annotation {
            if required(self.annotations.get(&ty))?.runtime() != sort {
                return Err("an update must preserve its numeric type".into());
            }
        }
        let captured = format!("v{}", env.len());
        let written = format!("w{}", self.a.node(decl.init).end);
        let mut inner = env.clone();
        if decl.writable {
            inner.writable.insert(decl.name, sort);
        }
        inner.insert(decl.name, Term::ret(sort, captured.clone()));
        inner.insert(step.target, Term::ret(sort, written.clone()));
        let body = self.stmts(rest, &inner, result)?;
        let next = step.update.1;
        // The old value and the write occupy distinct slots. A prefix
        // expression reads the new slot after the update.
        if step.postfix {
            let old = step.old.1;
            Ok(format!("(Term.bind {old} (fun {captured} => (Term.bind {next} (fun {written} => {body}))))"))
        } else {
            Ok(format!("(Term.bind {next} (fun {written} => (Term.bind (Term.ret {written}) (fun {captured} => {body}))))"))
        }
    }

    // Local writes have no escaping reference. Record the old value in
    // the initializer and bind its result exactly once, even for a dead
    // update. The new value is only visible to the remaining statements.
    fn local_write(
        &mut self,
        id: NodeId,
        name: &'static str,
        rest: &[NodeId],
        env: &Locals,
        result: Sort,
    ) -> Result<String> {
        let state = env.writable_sort(name)?;
        let init = self.update(id, name, state, env)?;
        let local = format!("w{}", self.a.node(id).end);
        let mut inner = env.clone();
        inner.insert(name, Term::ret(state, local.clone()));
        let body = self.stmts(rest, &inner, result)?;
        Ok(format!("(Term.bind {init} (fun {local} => {body}))"))
    }

    fn branch(&mut self, id: NodeId, env: &Locals, result: Sort) -> Result<String> {
        let a = self.a;
        if let Some(block) = a.node(id).as_block() {
            return self.stmts(a.node_array(required(block.statements)?).nodes, env, result);
        }
        self.stmts(&[id], env, result)
    }

    fn stmts(&mut self, ids: &[NodeId], env: &Locals, result: Sort) -> Result<String> {
        let Some((&id, rest)) = ids.split_first() else {
            return Err("missing return".into());
        };
        let a = self.a;
        let n = a.node(id);
        if matches!(n.kind, K::EmptyStatement | K::DebuggerStatement) {
            return self.stmts(rest, env, result);
        }
        if let Some(stmt) = n.as_expression_statement() {
            let expression = a.node(required(stmt.expression)?);
            if let Some(assignment) = expression.as_binary_expression() {
                let op = a.node(required(assignment.operator_token)?).kind.value();
                if (K::FirstAssignment.value()..=K::LastAssignment.value()).contains(&op) {
                    return self.local_write(id, ident(a, assignment.left)?, rest, env, result);
                }
            }
            if let Some((name, _)) = iteration::step_operand(a, required(stmt.expression)?)? {
                return self.local_write(id, name, rest, env, result);
            }
            let first = self.expr(stmt.expression, env)?;
            let next = self.stmts(rest, env, result)?;
            return Ok(first.then(Term(result, next)).1);
        }
        if let Some(switch) = n.as_switch_statement() {
            let key = self.expr(switch.expression, env)?.expect(Sort::Text)?;
            let block = required(a.node(required(switch.case_block)?).as_case_block())?;
            let clauses = a.node_array(required(block.clauses)?).nodes;
            let mut arms = Vec::new();
            let mut fallback = None;
            let mut remaining = env.clone();
            for (index, &clause) in clauses.iter().enumerate() {
                let item = a.node(clause);
                let (label, body, scope) = if let Some(case) = item.as_case_clause() {
                    let expr = required(case.expression)?;
                    required(a.node(expr).as_string_literal())?;
                    let scope = self.case_env(&mut remaining, switch.expression, expr);
                    (Some(self.quoted(expr)?), case.statements, scope)
                } else {
                    if index + 1 != clauses.len() || !rest.is_empty() {
                        return Err("default must be last".into());
                    }
                    (
                        None,
                        required(item.as_default_clause())?.statements,
                        remaining.clone(),
                    )
                };
                // A declaration directly in a clause has switch-wide TDZ
                // effects. Require a separate block for local variables.
                let &[stmt] = a.node_array(required(body)?).nodes else {
                    return Err("each case must return or contain one returning block".into());
                };
                if !matches!(a.node(stmt).kind, K::Block | K::ReturnStatement) {
                    return Err("expected a returning block or return in switch".into());
                }
                let value = self.branch(stmt, &scope, result)?;
                match label {
                    Some(literal) => arms.push(format!("({literal}, {value})")),
                    None => fallback = Some(value),
                }
            }
            let default = match fallback {
                Some(t) => t,
                None if rest.is_empty() => "(Term.fail .noReturn)".to_owned(),
                None => self.stmts(rest, &remaining, result)?,
            };
            return Ok(format!(
                "(Term.dispatch {key} [{}] {default})",
                arms.join(", ")
            ));
        }
        if n.as_variable_statement().is_some() {
            let decl = self.local_decl(id, env, true)?;
            if let Some(step) = self.numeric_step(decl.init, env)? {
                return self.capture_step(decl, step, rest, env, result);
            }
            let init = self.local_init(&decl, env)?;
            let LocalDecl { name, writable, .. } = decl;
            let local = format!("v{}", env.len());
            let mut inner = env.clone();
            if writable {
                inner.writable.insert(name, init.0);
            }
            inner.insert(name, Term::ret(init.0, local.clone()));
            let body = self.stmts(rest, &inner, result)?;
            return Ok(format!("(Term.bind {} (fun {local} => {body}))", init.1));
        }
        if let Some(e) = n.as_if_statement() {
            let cond = self.expr(e.expression, env)?.condition()?;
            let yes = self.branch(
                required(e.then_statement)?,
                &self.refine(e.expression, env, true),
                result,
            )?;
            let otherwise = self.refine(e.expression, env, false);
            let no = match e.else_statement {
                Some(id) if rest.is_empty() => self.branch(id, &otherwise, result)?,
                None => self.stmts(rest, &otherwise, result)?,
                _ => return Err("unexpected statements after if/else".into()),
            };
            return Ok(format!("(Term.branch {cond} {yes} {no})"));
        }
        if !rest.is_empty() {
            return Err(format!("unsupported sequence starting with {:?}", n.kind));
        }
        let ret = n
            .as_return_statement()
            .ok_or_else(|| format!("expected return, found {:?}", n.kind))?;
        if let Some(step) = self.numeric_step(required(ret.expression)?, env)? {
            return (if step.postfix { step.old } else { step.update }).expect(result);
        }
        self.targeted(ret.expression, env, result)
    }
}

pub(super) fn parse_checked(source: &str) -> Result<tsc_syntax::SourceFile> {
    parse_language(source, crate::Language::Ts)
}

pub(super) fn parse_language(
    source: &str,
    language: crate::Language,
) -> Result<tsc_syntax::SourceFile> {
    parse_isolated(source, language.snapshot())
}

pub(super) fn parse_declaration(source: &str) -> Result<tsc_syntax::SourceFile> {
    parse_isolated(source, "api.d.ts")
}

fn parse_isolated(source: &str, filename: &str) -> Result<tsc_syntax::SourceFile> {
    let options = ParseOptions {
        script_kind: tsc_syntax::ScriptKind::ensure_from_file_name(filename),
        ..ParseOptions::default()
    };
    let file = parse_source_file(filename, source, options, None);
    if !file.parse_diagnostics.is_empty() {
        return Err("parse error".into());
    }
    // Use the compiler's directive handling, including case folding and
    // leading trivia. Text in a string literal is ordinary program data.
    if file.check_directive() == Some(tsc_syntax::CheckDirective::NoCheck)
        || !file.comment_directives.is_empty()
    {
        return Err("diagnostic suppression is unsupported".into());
    }
    if !file.referenced_files.is_empty()
        || !file.type_reference_directives.is_empty()
        || !file.lib_reference_directives.is_empty()
        || !file.amd_dependencies.is_empty()
        || file.module_name.is_some()
    {
        return Err("external references and AMD directives are unsupported".into());
    }
    Ok(file)
}

pub fn translate(source: &str) -> Result<Program> {
    translate_file(&parse_checked(source)?, source)
}

pub(super) fn translate_file(file: &tsc_syntax::SourceFile, source: &str) -> Result<Program> {
    let a = &file.arena;
    let root = required(a.node(file.root).as_source_file())?;
    let statements = a.node_array(required(root.statements)?).nodes;
    let mut signatures = BTreeMap::new();
    let mut guards = BTreeMap::new();
    let mut guard_targets = BTreeMap::new();
    let mut definitions = String::new();
    let mut obligations = BTreeMap::new();
    let functions = declarations::collect(a, statements)?;
    let tokens = tokens::Tokens::collect(a, statements, source)?;
    for (i, fact) in tokens.equations.iter().enumerate() {
        definitions.push_str(&format!(
            "@[simp] theorem arithmetic{i} : {fact} := by decide +kernel\n"
        ));
    }
    let lines = tsc_diagnostics::compute_line_map(source);
    let mut locations = BTreeMap::new();
    for f in &functions {
        let pos = a.node(f.name_node).pos;
        let start = tsc_syntax::skip_trivia(source, pos as usize);
        let at = required(
            lines.line_and_character_byte(start.try_into().map_err(|_| "file too large")?),
        )?;
        locations.insert(
            f.index,
            format!("{} at {}:{}", f.name, at.line + 1, at.character + 1),
        );
    }
    let exports = functions
        .iter()
        .filter(|f| f.exported)
        .map(|f| f.name.to_owned())
        .collect();
    let manifest = functions
        .iter()
        .map(|f| f.manifest_entry(a))
        .collect::<Result<_>>()?;
    let mut domains = Domains::default();
    for f in &functions {
        if !f.predicate {
            domains
                .functions
                .insert(f.name, callable::Shape::from_function(f));
        }
    }
    for &id in statements {
        let node = a.node(id);
        let (name, params, mods, target) = if let Some(alias) = node.as_type_alias_declaration() {
            (
                alias.name,
                alias.type_parameters,
                alias.modifiers,
                required(alias.r#type)?,
            )
        } else if let Some(interface) = node.as_interface_declaration() {
            (
                interface.name,
                interface.type_parameters,
                interface.modifiers,
                id,
            )
        } else {
            continue;
        };
        let name = ident(a, name)?;
        if !declarations::plain(a, mods) {
            return Err(format!("{name}: expected a plain or exported data type"));
        }
        domains.register(a, name, params, target)?;
    }
    let global_undefined = !functions.iter().any(|f| f.name == "undefined");
    for f in &functions {
        let i = f.index;
        let name = f.name;
        let spec = name.ends_with("_ensures");
        if f.predicate {
            if spec {
                return Err(format!("{name}: reserved suffix _ensures"));
            }
            let term = guard::predicate(a, f.params, f.result, f.body, global_undefined)
                .ok_or_else(|| format!("{name}: unsupported type predicate"))?;
            guards.insert(name, i);
            let predicate = required(a.node(f.result).as_type_predicate())?;
            if let Ok(mask) = union_mask(a, required(predicate.r#type)?) {
                guard_targets.insert(i, mask);
            }
            definitions.push_str(&format!(
                "-- declaration {i}\n@[local simp] def pred{i} : Predicate := {term}\n-- end declaration\n"
            ));
            obligations.insert(i, (name.to_owned(), Obligation::Guard(i)));
        } else {
            let sig = signature(a, f, spec, &mut domains).map_err(|e| format!("{name}: {e}"))?;
            signatures.insert(name, sig);
        }
    }
    // An annotation can introduce a record or a literal domain that is
    // absent from every signature. Resolve it before emitting schemas.
    let annotations = tokens
        .annotations
        .iter()
        .map(|&ty| Ok((ty, domains.resolve(a, ty)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let mut literals = BTreeMap::new();
    let mut strings = BTreeSet::from([vec![], vec![97], vec![0xd800]]);
    let mut numbers = BTreeSet::new();
    let mut pending = BTreeMap::new();
    let mut casts = BTreeMap::new();
    let mut recursive = BTreeSet::new();
    let mut folds = BTreeMap::new();
    let mut operational_loops = BTreeMap::new();
    let mut order: Vec<_> = guards.values().copied().collect();
    let mut edges = Vec::new();
    let mut callees: BTreeMap<_, _> = order.iter().map(|&id| (id, BTreeSet::new())).collect();
    for (index, record) in domains.records.iter().enumerate() {
        definitions.push_str(&record.declarations(index));
    }
    for (&name, sig) in &signatures {
        if sig.spec {
            let base = name.strip_suffix("_ensures").unwrap();
            if !signatures.get(base).is_some_and(|s| !s.spec) {
                return Err(format!("orphan contract {name}"));
            }
        } else {
            let key = format!("{name}_ensures");
            let spec = signatures
                .get(key.as_str())
                .ok_or_else(|| format!("{name}: missing {key}"))?;
            let params: Vec<_> = sig.params.iter().map(|p| p.1).collect();
            if spec.result != Sort::Bool
                || !spec
                    .params
                    .iter()
                    .map(|p| p.1)
                    .eq(params.iter().copied().chain([sig.result]))
            {
                return Err(format!(
                    "{key} must take the original arguments and the result, and return boolean"
                ));
            }
            obligations.insert(
                sig.index,
                (
                    name.to_owned(),
                    Obligation::Function {
                        implementation: sig.index,
                        contract: spec.index,
                        result: sig.result,
                        params,
                    },
                ),
            );
        }
        let mut lower = Lower {
            positions: BTreeMap::new(),
            recursive: None,
            labels: &domains.labels,
            annotations: &annotations,
            records: &domains.records,
            casts: &mut casts,
            a,
            signatures: &signatures,
            guards: &guards,
            guard_targets: &guard_targets,
            declaration: sig.index,
            literals: &mut literals,
            strings: &mut strings,
            tokens: &tokens,
            numbers: &mut numbers,
            calls: BTreeSet::new(),
            spec: sig.spec,
        };
        let mut env = Locals::new();
        let mut args = String::new();
        for (i, &(param, sort)) in sig.params.iter().enumerate() {
            env.insert(param, Term::ret(sort.runtime(), format!("v{i}")));
            args.push_str(&format!(" (v{i} : {})", sort.lean()));
        }
        let block = a.node(sig.body).as_block();
        if let Some(lines) = block
            .and_then(|b| b.statements)
            .map(|id| a.node_array(id).nodes)
            .filter(|lines| {
                lines.iter().any(|&node| {
                    matches!(
                        a.node(node).kind,
                        K::ForOfStatement | K::ForStatement | K::WhileStatement
                    )
                })
            })
        {
            if let &[iter, ret] = lines {
                let (def, execution) = lower
                    .search_loop(sig, &env, &args, iter, ret)
                    .map_err(|e| format!("{name}: {e}"))?;
                operational_loops.insert(sig.index, execution);
                pending.insert(sig.index, (lower.calls, def));
                continue;
            }
            let lowered = lower
                .iteration(sig, &env, &args, lines)
                .map_err(|e| format!("{name}: {e}"))?;
            if let Some(execution) = lowered.execution {
                operational_loops.insert(sig.index, execution);
            }
            if let Some(state) = lowered.closed {
                folds.insert(sig.index, state);
            }
            pending.insert(sig.index, (lower.calls, lowered.code));
            continue;
        }
        if let Some(def) = lower
            .reduced_function(sig, &env)
            .map_err(|e| format!("{name}: {e}"))?
        {
            folds.insert(
                sig.index,
                if sig.spec {
                    sig.params.last().expect("checked result parameter").1
                } else {
                    sig.result
                },
            );
            pending.insert(sig.index, (lower.calls, def));
            continue;
        }
        let body = if block.is_some() {
            lower.branch(sig.body, &env, sig.result.runtime())
        } else {
            lower.targeted(Some(sig.body), &env, sig.result.runtime())
        }
        .map_err(|e| format!("{name}: {e}"))?;
        if lower.calls.contains(&sig.index) {
            let def = lower
                .countdown(sig, &env)
                .map_err(|e| format!("{name}: {e}"))?;
            recursive.insert(sig.index);
            pending.insert(sig.index, (lower.calls, def));
            continue;
        }
        let body = lower.restrict_labels(sig.result, body);
        let call = (0..sig.params.len())
            .map(|j| format!(" v{j}"))
            .collect::<String>();
        let id = sig.index;
        let result = sig.result.lean();
        let def = format!(
            "@[local simp] def src{id}{args} : Term ({result}) := {body}
@[local simp] def f{id}{args} : Outcome ({result}) := (src{id}{call}).out
theorem lower{id}{args} : (src{id}{call}).out = f{id}{call} := rfl\n"
        );
        pending.insert(sig.index, (lower.calls, def));
    }
    if obligations.is_empty() {
        return Err("expected at least one function".into());
    }
    let record_proofs = records::projections(&mut definitions, &domains.records, &casts);
    // Definitions are emitted only after all callees. A cycle is never
    // interpreted as a trusted hypothesis, even in a dead branch.
    while !pending.is_empty() {
        let Some((&id, _)) = pending
            .iter()
            .find(|(_, (deps, _))| deps.iter().all(|d| !pending.contains_key(d)))
        else {
            return Err("recursive call graph is unsupported".into());
        };
        let (deps, def) = pending.remove(&id).unwrap();
        order.push(id);
        edges.extend(deps.iter().map(|&target| (id, target)));
        let mut reachable = deps.clone();
        for d in deps {
            reachable.extend(&callees[&d]);
        }
        callees.insert(id, reachable);
        definitions.push_str(&format!("-- declaration {id}\n{def}\n-- end declaration\n"));
    }
    for (index, record) in domains.records.iter().enumerate() {
        record.index_equations(index, &mut definitions);
    }
    Ok(Program {
        locations,
        manifest,
        exports,
        order,
        edges,
        folds,
        operational_loops,
        recursive,
        callees,
        records: domains.records,
        record_proofs,
        labels: domains.labels,
        definitions,
        claims: obligations.into_values().collect(),
        literals,
        strings,
        quoted: tokens.quoted.values,
        integers: tokens.big.values,
        numerals: tokens.numeric.values,
        numbers,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_decoded_predicate() {
        let source = r#"function f(x: (number | null) & number): x is number {
            return typeof x !== "obj\u0065ct";
        }"#;
        let p = translate(source).unwrap();
        assert!(p.definitions.contains("⟨(.inter (.union (.atom .num) (.atom .null)) (.atom .num)), (.atom .num), (.neg (.test .obj))⟩"));
    }

    #[test]
    fn rejects_partial_coverage() {
        for source in [
            "",
            "function f(x: string): x is string { return true; } const a = 1;",
            "function f(x: unknown): x is string { return false; }",
            "function f(x: string): x is string { return typeof y === 'string'; }",
            "function f(x: string): y is string { return true; }",
            "function f(x?: string): x is string { return true; }",
            "function f(x: string): x is string { return typeof x === 'other'; }",
            "function f(x: string): x is string { return g(x); }",
            "function f(x: string): x is string { x = ''; return true; }",
            "function f(x: string): x is string { return true",
            "function f(x: bigint): bigint {return x;}",
            "function f_ensures(x: bigint): boolean {return true;}",
            "function f(): bigint {return f();} function f_ensures(r: bigint): boolean {return true;}",
        ] {
            assert!(translate(source).is_err(), "{source}");
        }
    }
}
