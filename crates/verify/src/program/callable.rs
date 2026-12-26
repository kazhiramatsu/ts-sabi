//! Erased projections from one non-generic signature. Resolve 'typeof' only
//! at the top level, where a parameter cannot shadow a function binding.
use super::{
    declarations::Function, ident, required, required_parameter, Domains, NodeArena, NodeId,
    Result, Sort, K,
};
use std::collections::BTreeSet;
use tsc_syntax::NodeArrayId;

#[derive(Clone, Copy)]
pub(super) struct Shape {
    construct: bool,
    params: NodeArrayId,
    result: NodeId,
}

impl Shape {
    pub(super) fn from_function(f: &Function) -> Self {
        Self {
            construct: false,
            params: f.params,
            result: f.result,
        }
    }

    fn parse(a: &NodeArena, id: NodeId) -> Result<Option<Self>> {
        let t = a.node(id);
        let (construct, generics, parameters, result, modifiers) =
            if let Some(f) = t.as_function_type() {
                (
                    false,
                    f.type_parameters,
                    f.parameters,
                    f.r#type,
                    f.modifiers,
                )
            } else if let Some(f) = t.as_constructor_type() {
                (true, f.type_parameters, f.parameters, f.r#type, f.modifiers)
            } else {
                let members = t.as_type_literal().and_then(|t| t.members).or_else(|| {
                    t.as_interface_declaration()
                        .filter(|t| t.heritage_clauses.is_none())
                        .and_then(|t| t.members)
                });
                let Some(members) = members else {
                    return Ok(None);
                };
                let &[item] = a.node_array(members).nodes else {
                    return Ok(None);
                };
                let sig = a.node(item);
                if let Some(f) = sig.as_call_signature() {
                    (false, f.type_parameters, f.parameters, f.r#type, None)
                } else if let Some(f) = sig.as_construct_signature() {
                    (true, f.type_parameters, f.parameters, f.r#type, None)
                } else {
                    return Ok(None);
                }
            };
        if generics.is_some() || modifiers.is_some() {
            return Err("expected a plain, non-generic signature".into());
        }
        let shape = Self {
            construct,
            params: required(parameters)?,
            result: required(result)?,
        };
        let mut names = BTreeSet::new();
        for &id in a.node_array(shape.params).nodes {
            let (name, ty) = required_parameter(a, id)?;
            if !names.insert(name) {
                return Err(format!("duplicate parameter {name}"));
            }
            simple(a, ty)?;
        }
        simple(a, shape.result)?;
        Ok(Some(shape))
    }
}

fn simple(a: &NodeArena, id: NodeId) -> Result<Option<&'static str>> {
    if let Some(r) = a.node(id).as_type_reference() {
        if r.type_arguments.is_none() {
            return Ok(Some(ident(a, r.type_name)?));
        }
    }
    match a.node(id).kind {
        K::StringKeyword | K::NumberKeyword | K::BigIntKeyword | K::BooleanKeyword => Ok(None),
        _ => Err("expected a primitive or named signature type".into()),
    }
}

impl Domains {
    pub(super) fn callable(&self, a: &NodeArena, id: NodeId) -> Result<Option<Shape>> {
        if let Some(q) = a.node(id).as_type_query() {
            if q.type_arguments.is_some() {
                return Err("generic type query".into());
            }
            let name = ident(a, q.expr_name)?;
            return self
                .functions
                .get(name)
                .copied()
                .map(Some)
                .ok_or_else(|| format!("unknown function {name}"));
        }
        Shape::parse(a, id)
    }

    pub(super) fn projection(
        &self,
        a: &NodeArena,
        id: NodeId,
        allow_query: bool,
    ) -> Result<Option<Sort>> {
        let (base, key) = if let Some(t) = a.node(id).as_indexed_access_type() {
            (required(t.object_type)?, Some(required(t.index_type)?))
        } else {
            (id, None)
        };
        let Some(r) = a.node(base).as_type_reference() else {
            return Ok(None);
        };
        let op = ident(a, r.type_name)?;
        let construct = match (op, key.is_some()) {
            ("ReturnType", false) | ("Parameters", true) => false,
            ("InstanceType", false) | ("ConstructorParameters", true) => true,
            _ => return Ok(None),
        };
        let &[target] = a.node_array(required(r.type_arguments)?).nodes else {
            return Err(format!("{op}: expected one signature"));
        };
        let shape = if allow_query && a.node(target).kind == K::TypeQuery {
            required(self.callable(a, target)?)?
        } else {
            let name = required(simple(a, target)?)?;
            *self
                .callables
                .get(name)
                .ok_or_else(|| format!("unknown signature {name}"))?
        };
        if shape.construct != construct {
            return Err(format!("{op}: wrong signature kind"));
        }
        let selected = if let Some(key) = key {
            let lit = required(a.node(key).as_literal_type())?;
            let n = required(a.node(required(lit.literal)?).as_numeric_literal())?;
            let index = required(a.text_str(n.text))?
                .parse::<u32>()
                .map_err(|_| "expected a parameter index")?;
            let arg = a
                .node_array(shape.params)
                .nodes
                .get(index as usize)
                .ok_or("parameter index out of range")?;
            required_parameter(a, *arg)?.1
        } else {
            shape.result
        };
        // Never follow a chain of function annotations recursively. A named
        // projection must already denote a concrete data domain.
        match simple(a, selected)? {
            Some(name) => self
                .aliases
                .get(name)
                .copied()
                .map(Some)
                .ok_or_else(|| format!("unknown projected type {name}")),
            None => Sort::parse(a, selected).map(Some),
        }
    }
}
