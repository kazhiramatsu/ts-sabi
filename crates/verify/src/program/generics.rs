//! Closed applications of data types. A formal belongs only to the
//! declaration that introduces it. Never substitute the key in { T: T }.
use super::{ident, required, Domains, Element, NodeArena, NodeId, Result, Sort, K};
use std::collections::BTreeMap;
use tsc_syntax::NodeArrayId;

pub(super) type Bindings = BTreeMap<&'static str, Sort>;

pub(crate) fn builtin(name: &str) -> bool {
    matches!(
        name,
        "ReadonlyArray"
            | "Pick"
            | "Omit"
            | "Record"
            | "Readonly"
            | "Required"
            | "ReturnType"
            | "InstanceType"
            | "Parameters"
            | "ConstructorParameters"
    )
}

pub(super) struct Template {
    params: Vec<&'static str>,
    body: NodeId,
}

pub(crate) fn parameters(a: &NodeArena, params: Option<NodeArrayId>) -> Result<Vec<&'static str>> {
    let Some(params) = params else {
        return Ok(Vec::new());
    };
    let mut names = Vec::new();
    for &id in a.node_array(params).nodes {
        let p = required(a.node(id).as_type_parameter())?;
        let name = ident(a, p.name)?;
        if p.modifiers.is_some()
            || p.constraint.is_some()
            || p.r#default.is_some()
            || p.expression.is_some()
            || names.contains(&name)
            || matches!(
                name,
                "string" | "bigint" | "number" | "boolean" | "readonly"
            )
        {
            return Err(format!("{name}: expected a plain, distinct type parameter"));
        }
        names.push(name);
    }
    if names.is_empty() {
        return Err("empty type parameter list".into());
    }
    Ok(names)
}

pub(super) fn lookup(a: &NodeArena, id: NodeId, slots: &Bindings) -> Result<Option<Sort>> {
    let Some(r) = a.node(id).as_type_reference() else {
        return Ok(None);
    };
    if r.type_arguments.is_some() {
        return Err("nested type application is unsupported".into());
    }
    Ok(slots.get(ident(a, r.type_name)?).copied())
}

impl Domains {
    pub(super) fn register(
        &mut self,
        a: &NodeArena,
        name: &'static str,
        params: Option<NodeArrayId>,
        body: NodeId,
    ) -> Result<()> {
        if self.aliases.contains_key(name)
            || self.templates.contains_key(name)
            || self.tuples.contains_key(name)
            || self.callables.contains_key(name)
        {
            return Err(format!("duplicate type declaration {name}"));
        }
        if builtin(name) {
            return Err(format!("cannot shadow the built-in {name}"));
        }
        let params = parameters(a, params)?;
        if params.is_empty() {
            if let Some(shape) = self.callable(a, body)? {
                self.callables.insert(name, shape);
                return Ok(());
            }
            if let Some(sort) = self.projection(a, body, true)? {
                self.aliases.insert(name, sort);
                return Ok(());
            }
            if let Some(layout) = super::tuple::Layout::parse(a, body)? {
                self.tuples.insert(name, layout);
                return Ok(());
            }
            let sort = self.resolve(a, body)?;
            self.aliases.insert(name, sort);
        } else {
            self.templates.insert(name, Template { params, body });
        }
        Ok(())
    }

    pub(super) fn apply(&mut self, a: &NodeArena, name: &str, args: NodeArrayId) -> Result<Sort> {
        if builtin(name) && name != "ReadonlyArray" {
            return self.utility(a, name, a.node_array(args).nodes);
        }
        if let Some(t) = self.templates.get(name) {
            if a.node(t.body).kind == K::ConditionalType {
                let ([param], &[arg]) = (t.params.as_slice(), a.node_array(args).nodes) else {
                    return Err(format!("{name}: expected one array inference argument"));
                };
                let (param, body) = (*param, t.body);
                let ty = self.resolve(a, arg)?;
                return self.element_condition(a, body, &Bindings::from([(param, ty)]));
            }
        }
        let args = a
            .node_array(args)
            .nodes
            .iter()
            .map(|&id| match a.node(id).kind {
                K::BigIntKeyword | K::BooleanKeyword | K::NumberKeyword | K::StringKeyword => {
                    Sort::parse(a, id)
                }
                _ => Err(format!("{name}: expected primitive type arguments")),
            })
            .collect::<Result<Vec<_>>>()?;
        if name == "ReadonlyArray" {
            let [element] = args.as_slice() else {
                return Err("expected one array element type".into());
            };
            return Ok(Sort::Array(Element::from_sort(*element)?));
        }
        let template = self
            .templates
            .get(name)
            .ok_or_else(|| format!("unknown generic type {name}"))?;
        if template.params.len() != args.len() {
            return Err(format!(
                "{name}: expected {} type arguments",
                template.params.len()
            ));
        }
        let slots = template.params.iter().copied().zip(args).collect();
        self.resolve_with(a, template.body, &slots)
    }
}
