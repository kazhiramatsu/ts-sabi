//! Resolve a tuple type used by an indexed access in an annotation.
//! In particular, T[number] is a type union and performs no runtime read.
use super::{required, unions::UNDEFINED, NodeArena, NodeId, Result, Sort, K};

pub(super) struct Layout {
    fixed: Vec<u8>,
    rest: Option<u8>,
}

fn primitive(a: &NodeArena, id: NodeId) -> Result<u8> {
    match a.node(id).kind {
        K::BigIntKeyword | K::StringKeyword | K::BooleanKeyword | K::NumberKeyword => {
            Sort::parse(a, id)?.mask()
        }
        _ => Err("expected a primitive tuple element".into()),
    }
}

impl Layout {
    pub(super) fn parse(a: &NodeArena, id: NodeId) -> Result<Option<Self>> {
        let t = a.node(id);
        let body = match t.as_type_operator() {
            Some(op) if op.operator == K::ReadonlyKeyword => a.node(required(op.r#type)?),
            _ => t,
        };
        let Some(tuple) = body.as_tuple_type() else {
            return Ok(None);
        };
        let mut fixed = Vec::new();
        let mut rest = None;
        let mut optional = false;
        for &item in a.node_array(required(tuple.elements)?).nodes {
            if rest.is_some() {
                return Err("only a final tuple rest element is supported".into());
            }
            let node = a.node(item);
            let (ty, is_rest, opt) = if let Some(named) = node.as_named_tuple_member() {
                (
                    required(named.r#type)?,
                    named.dot_dot_dot_token.is_some(),
                    named.question_token.is_some(),
                )
            } else if let Some(span) = node.as_rest_type() {
                (required(span.r#type)?, true, false)
            } else if let Some(span) = node.as_optional_type() {
                (required(span.r#type)?, false, true)
            } else {
                (item, false, false)
            };
            if is_rest {
                if opt {
                    return Err("a rest element cannot be optional".into());
                }
                let array = required(a.node(ty).as_array_type())?;
                rest = Some(primitive(a, required(array.element_type)?)?);
            } else {
                if optional && !opt {
                    return Err("required tuple element follows an optional element".into());
                }
                optional = opt;
                let atom = primitive(a, ty)?;
                fixed.push(if opt { atom | UNDEFINED } else { atom });
            }
        }
        if fixed.is_empty() && rest.is_none() {
            return Err("empty tuple has no index type".into());
        }
        Ok(Some(Self { fixed, rest }))
    }

    pub(super) fn project(&self, a: &NodeArena, id: NodeId) -> Result<Sort> {
        let index = a.node(id);
        let mask = if index.kind == K::NumberKeyword {
            self.fixed
                .iter()
                .copied()
                .fold(self.rest.unwrap_or(0), |a, b| a | b)
        } else {
            let value = required(index.as_literal_type())?;
            let literal = required(a.node(required(value.literal)?).as_numeric_literal())?;
            let i = required(a.text_str(literal.text))?
                .parse::<u32>()
                .map_err(|_| "expected a tuple index")?;
            if i == u32::MAX {
                return Err("tuple index exceeds the array index range".into());
            }
            self.fixed
                .get(i as usize)
                .copied()
                .or(self.rest)
                .ok_or("tuple index out of range")?
        };
        Ok(match mask {
            1 => Sort::Text,
            2 => Sort::Number,
            4 => Sort::Big,
            8 => Sort::Bool,
            other => Sort::Union(other),
        })
    }
}
