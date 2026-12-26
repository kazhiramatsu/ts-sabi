//! A binding keeps its original payload. The source interpreter
//! independently filters its possible variants before checking each
//! conversion or access to a field with more than one primitive type.
use super::{ident, Field, Literal, Locals, Lower, NodeArena, NodeId, Record, Row, Sort, K};
use crate::guard;
use crate::program::{tag_terms, tags, Term};

fn ungroup(a: &NodeArena, id: Option<NodeId>) -> Option<NodeId> {
    let mut id = id?;
    while let Some(p) = a.node(id).as_parenthesized_expression() {
        id = p.expression?;
    }
    Some(id)
}

fn property(a: &NodeArena, id: Option<NodeId>, local: &str) -> Option<&'static str> {
    let p = a.node(ungroup(a, id)?).as_property_access_expression()?;
    if ident(a, ungroup(a, p.expression)).ok()? != local {
        return None;
    }
    ident(a, p.name).ok()
}

enum Test {
    Unknown,
    Fixed(bool),
    TypeOf(&'static str, &'static str),
    Truth(&'static str),
    Equals(&'static str, Literal),
    Not(Box<Test>),
    Both(Box<Test>, Box<Test>),
    Either(Box<Test>, Box<Test>),
}

impl Test {
    fn compare(a: &NodeArena, local: &str, x: Option<NodeId>, y: Option<NodeId>) -> Option<Self> {
        Some(Self::Equals(
            property(a, x, local)?,
            Literal::parse(a, ungroup(a, y)?)?,
        ))
    }

    fn parse(a: &NodeArena, local: &str, id: Option<NodeId>) -> Option<Self> {
        let n = a.node(ungroup(a, id)?);
        if matches!(n.kind, K::TrueKeyword | K::FalseKeyword) {
            return Some(Self::Fixed(n.kind == K::TrueKeyword));
        }
        if let Some(p) = n.as_prefix_unary_expression() {
            if p.operator == K::ExclamationToken {
                return Some(Self::Not(Box::new(Self::parse(a, local, p.operand)?)));
            }
            return None;
        }
        if let Some(e) = n.as_binary_expression() {
            let op = a.node(e.operator_token?).kind;
            return match op {
                K::EqualsEqualsEqualsToken | K::ExclamationEqualsEqualsToken => {
                    let t = match guard::comparison(a, e.left?, op, e.right?, false) {
                        Some(guard::Comparison {
                            operand,
                            test: guard::Test::TypeOf(tag),
                            ..
                        }) => Self::TypeOf(property(a, Some(operand), local)?, tag),
                        _ => Self::compare(a, local, e.left, e.right)
                            .or_else(|| Self::compare(a, local, e.right, e.left))?,
                    };
                    Some(if op == K::EqualsEqualsEqualsToken {
                        t
                    } else {
                        Self::Not(Box::new(t))
                    })
                }
                K::AmpersandAmpersandToken | K::BarBarToken => {
                    let left = Box::new(Self::parse(a, local, e.left).unwrap_or(Self::Unknown));
                    let right = Box::new(Self::parse(a, local, e.right).unwrap_or(Self::Unknown));
                    Some(if op == K::AmpersandAmpersandToken {
                        Self::Both(left, right)
                    } else {
                        Self::Either(left, right)
                    })
                }
                _ => None,
            };
        }
        Some(Self::Truth(property(a, id, local)?))
    }

    fn possible(&self, row: &Row, b: bool) -> bool {
        let known = |k: &str| match row.get(k) {
            Some(Field::Constant(literal)) => Some(literal),
            _ => None,
        };
        match self {
            Self::Unknown => true,
            Self::Fixed(value) => *value == b,
            Self::TypeOf(k, tag) => row
                .get(k)
                .is_none_or(|f| (tags(f.mask()).next() == Some(*tag)) == b),
            Self::Truth(k) => known(k).is_none_or(|x| match x {
                Literal::Text(s) => s.is_empty() != b,
                Literal::Bool(value) => *value == b,
            }),
            Self::Equals(k, v) => known(k).is_none_or(|x| (x == v) == b),
            Self::Not(x) => x.possible(row, !b),
            Self::Both(x, y) | Self::Either(x, y) => {
                if matches!(self, Self::Both(..)) == b {
                    x.possible(row, b) && y.possible(row, b)
                } else {
                    x.possible(row, b) || y.possible(row, b)
                }
            }
        }
    }
}

impl Record {
    fn filter(&self, env: &mut Locals, local: &'static str, test: &Test, truth: bool) {
        let mut result = Vec::new();
        for (i, row) in self.rows.iter().enumerate() {
            if env
                .candidates
                .get(local)
                .is_some_and(|rows| !rows.contains(&i))
            {
                continue;
            }
            if test.possible(row, truth) {
                result.push(i);
            }
        }
        env.candidates.insert(local, result);
    }

    pub(in crate::program) fn observe(
        &self,
        env: &mut Locals,
        local: &'static str,
        a: &NodeArena,
        expr: Option<NodeId>,
        truth: bool,
    ) {
        if let Some(test) = Test::parse(a, local, expr) {
            self.filter(env, local, &test, truth);
        }
    }

    pub(in crate::program) fn narrow_field(
        &self,
        env: &Locals,
        a: &NodeArena,
        expr: Option<NodeId>,
        key: &str,
        value: Term,
    ) -> Term {
        let Sort::Union(all) = value.0 else {
            return value;
        };
        let Some(rows) = ident(a, ungroup(a, expr))
            .ok()
            .and_then(|name| env.candidates.get(name))
        else {
            return value;
        };
        let mask = rows
            .iter()
            .filter_map(|&i| self.rows[i].get(key))
            .fold(0, |m, f| m | f.mask());
        if mask == 0 || mask == all {
            return value;
        }
        Term::from_value(
            mask,
            format!("(Term.restrictValue [{}] {})", tag_terms(mask), value.1),
        )
    }
}

impl Lower<'_> {
    pub(in crate::program) fn case_env(
        &self,
        env: &mut Locals,
        key: Option<NodeId>,
        label: NodeId,
    ) -> Locals {
        let mut selected = env.clone();
        let tested = env.iter().find_map(|(&name, term)| {
            let Sort::Record(id) = term.0 else {
                return None;
            };
            Some((id, name, Test::compare(self.a, name, key, Some(label))?))
        });
        if let Some((id, name, test)) = tested {
            self.records[id].filter(env, name, &test, false);
            self.records[id].filter(&mut selected, name, &test, true);
        }
        selected
    }
}
