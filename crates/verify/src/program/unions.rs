//! Checked boxing and unboxing for primitives, including nullable results.
use super::{
    generics::{self, Bindings},
    required, NodeArena, NodeId, Result, Sort, Term, K,
};

pub(super) const NULL: u8 = 32;
pub(super) const UNDEFINED: u8 = 64;
const NULLISH: u8 = NULL | UNDEFINED;
pub(super) const TRUTHY: u8 = 1 | 2 | 4 | 8 | 16;
pub(super) const FALSY: u8 = 1 | 2 | 4 | 8 | NULLISH;

pub const TAGS: [&str; 7] = ["str", "num", "big", "bool", "sym", "null", "undef"];

pub(super) fn union_mask(a: &NodeArena, id: NodeId) -> Result<u8> {
    mask_with(a, id, &Bindings::new())
}

pub(super) fn mask_with(a: &NodeArena, id: NodeId, slots: &Bindings) -> Result<u8> {
    let n = a.node(id);
    Ok(match n.kind {
        K::TypeReference => generics::lookup(a, id, slots)?
            .ok_or("unknown union member")?
            .mask()?,
        K::StringKeyword => 1,
        K::NumberKeyword => 2,
        K::BigIntKeyword => 4,
        K::BooleanKeyword => 8,
        K::SymbolKeyword => 16,
        K::LiteralType
            if a.node(required(required(n.as_literal_type())?.literal)?)
                .kind
                == K::NullKeyword =>
        {
            NULL
        }
        K::UndefinedKeyword => UNDEFINED,
        K::ParenthesizedType => mask_with(
            a,
            required(required(n.as_parenthesized_type())?.r#type)?,
            slots,
        )?,
        K::UnionType => {
            let mut mask = 0;
            for &child in a
                .node_array(required(required(n.as_union_type())?.types)?)
                .nodes
            {
                mask |= mask_with(a, child, slots)?;
            }
            if mask == 0 {
                return Err("empty domain".into());
            }
            mask
        }
        _ => return Err(format!("unsupported union member {:?}", n.kind)),
    })
}

pub fn tags(mask: u8) -> impl Iterator<Item = &'static str> {
    TAGS.into_iter()
        .enumerate()
        .filter_map(move |(i, tag)| (mask & (1 << i) != 0).then_some(tag))
}

pub fn tag_terms(mask: u8) -> String {
    tags(mask)
        .map(|t| format!("Atom.{t}"))
        .collect::<Vec<_>>()
        .join(", ")
}

impl Sort {
    pub(super) fn mask(self) -> Result<u8> {
        Ok(match self {
            Sort::Text | Sort::Labels(_) => 1,
            Sort::Number => 2,
            Sort::Big => 4,
            Sort::Bool => 8,
            Sort::Union(mask) => mask,
            _ => return Err("expected a primitive type".into()),
        })
    }
}

impl Term {
    // Native search and relative indexing return undefined for a miss.
    pub(super) fn optional(item: Sort, term: String) -> Result<Self> {
        let ctor = match item {
            Sort::Big => "big",
            Sort::Bool => "bool",
            Sort::Number => "num",
            Sort::Text => "str",
            _ => return Err("expected a scalar array or string".into()),
        };
        Ok(Self(Sort::Union(item.mask()? | UNDEFINED), format!(
            "(Term.unary {term} (fun hit => match hit with | some v => Value.{ctor} v | none => Value.undef))"
        )))
    }

    pub(super) fn condition(self) -> Result<String> {
        match self.0 {
            Sort::Bool => Ok(self.1),
            Sort::Record(_) | Sort::Array(_) => {
                Ok(format!("(Term.unary {} (fun _ => true))", self.1))
            }
            _ => Ok(format!("(Term.truth {})", self.boxed()?)),
        }
    }

    pub(super) fn logical(self, and: bool, right: Self) -> Result<Self> {
        if self.0 == Sort::Bool && right.0 == Sort::Bool {
            let op = if and { "andThen" } else { "orElse" };
            return Ok(Self(
                Sort::Bool,
                format!("(Term.{op} {} {})", self.1, right.1),
            ));
        }
        if matches!(self.0, Sort::Array(_) | Sort::Record(_)) {
            return if and {
                Ok(Self(
                    right.0,
                    format!("(Term.bind {} (fun _ => {}))", self.1, right.1),
                ))
            } else {
                Ok(self)
            };
        }
        let lhs = self.0.mask()?;
        let (keep, proceed) = if and {
            (FALSY, TRUTHY)
        } else {
            (TRUTHY, FALSY)
        };
        let mask = (lhs & keep)
            | if lhs & proceed == 0 {
                0
            } else {
                right.0.mask()?
            };
        Ok(Self::from_value(
            mask,
            format!("(Term.logical {and} {} {})", self.boxed()?, right.boxed()?),
        ))
    }

    pub(super) fn boxed(self) -> Result<String> {
        let ctor = match self.0 {
            Sort::Big => "big",
            Sort::Bool => "bool",
            Sort::Number => "num",
            Sort::Text | Sort::Labels(_) => "str",
            Sort::Union(_) => return Ok(self.1),
            Sort::Record(_) | Sort::Array(_) => return Err("expected a primitive value".into()),
        };
        Ok(format!("(Term.unary {} Value.{ctor})", self.1))
    }

    // Check the actual value whenever a function boundary narrows a union.
    pub(super) fn returned(self, sort: Sort) -> Result<String> {
        match (self.0, sort) {
            (_, Sort::Union(mask)) => Ok(format!(
                "(Term.restrictValue [{}] {})",
                tag_terms(mask),
                self.boxed()?
            )),
            (Sort::Union(_), Sort::Big | Sort::Text | Sort::Number | Sort::Bool) => {
                Ok(format!("(Term.bind {} Term.as{sort:?})", self.1))
            }
            _ => self.expect(sort),
        }
    }

    pub(super) fn from_value(mask: u8, body: String) -> Self {
        let sort = match mask {
            1 => Sort::Text,
            2 => Sort::Number,
            4 => Sort::Big,
            8 => Sort::Bool,
            _ => return Self(Sort::Union(mask), body),
        };
        Self(sort, format!("(Term.bind {body} Term.as{sort:?})"))
    }

    pub(super) fn coalesce(self, fallback: Term) -> Result<Self> {
        let lhs = self.0.mask()?;
        let rhs = fallback.0.mask()?;
        let mask = (lhs & !NULLISH) | if lhs & NULLISH != 0 { rhs } else { 0 };
        Ok(Self::from_value(
            mask,
            format!("(Term.coalesce {} {})", self.boxed()?, fallback.boxed()?),
        ))
    }

    pub(super) fn branch(cond: String, yes: Term, no: Term) -> Result<Self> {
        if yes.0 == no.0 {
            return Ok(Self(
                yes.0,
                format!("(Term.branch {cond} {} {})", yes.1, no.1),
            ));
        }
        let mask = yes.0.mask()? | no.0.mask()?;
        Ok(Self::from_value(
            mask,
            format!("(Term.branch {cond} {} {})", yes.boxed()?, no.boxed()?),
        ))
    }
}
