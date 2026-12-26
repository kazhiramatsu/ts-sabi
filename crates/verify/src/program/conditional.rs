//! Closed tests against a readonly array. An inferred variable is in
//! scope only in the true arm, even if it shadows the input parameter.
use super::{generics::Bindings, ident, required, Domains, NodeArena, NodeId, Result, Sort, K};

fn reference(a: &NodeArena, id: Option<NodeId>) -> Result<&'static str> {
    let ty = required(a.node(required(id)?).as_type_reference())?;
    if ty.type_arguments.is_some() {
        return Err("expected a simple type reference".into());
    }
    ident(a, ty.type_name)
}

pub(crate) fn binder(a: &NodeArena, extends: NodeId) -> Result<&'static str> {
    let node = a.node(extends);
    let infer = if let Some(op) = node.as_type_operator() {
        if op.operator != K::ReadonlyKeyword {
            return Err("expected readonly (infer U)[]".into());
        }
        let array = required(a.node(required(op.r#type)?).as_array_type())?;
        let group = required(
            a.node(required(array.element_type)?)
                .as_parenthesized_type(),
        )?;
        required(group.r#type)?
    } else {
        let ty = required(node.as_type_reference())?;
        let &[arg] = a.node_array(required(ty.type_arguments)?).nodes else {
            return Err("expected one inferred array element".into());
        };
        if ident(a, ty.type_name)? != "ReadonlyArray" {
            return Err("expected ReadonlyArray<infer U>".into());
        }
        arg
    };
    let pattern = required(a.node(infer).as_infer_type())?;
    let p = required(
        a.node(required(pattern.type_parameter)?)
            .as_type_parameter(),
    )?;
    if p.modifiers.is_some()
        || p.constraint.is_some()
        || p.r#default.is_some()
        || p.expression.is_some()
    {
        return Err("expected an unconstrained infer variable".into());
    }
    ident(a, p.name)
}

impl Domains {
    pub(super) fn element_condition(
        &mut self,
        a: &NodeArena,
        id: NodeId,
        slots: &Bindings,
    ) -> Result<Sort> {
        let test = required(a.node(id).as_conditional_type())?;
        let name = reference(a, test.check_type)?;
        if !slots.is_empty() && (!slots.contains_key(name) || slots.contains_key("ReadonlyArray")) {
            return Err("expected a test on the generic parameter".into());
        }
        let input = self.resolve_with(a, required(test.check_type)?, slots)?;
        let variable = binder(a, required(test.extends_type)?)?;
        if reference(a, test.true_type)? != variable {
            return Err("expected the inferred type in the true branch".into());
        }
        let other = required(test.false_type)?;
        let fallback = match a.node(other).kind {
            K::NeverKeyword => None,
            K::TypeReference if reference(a, Some(other))? == name => Some(input),
            K::BigIntKeyword | K::BooleanKeyword | K::NumberKeyword | K::StringKeyword => {
                Some(Sort::parse(a, other)?)
            }
            _ => return Err("unsupported fallback for array inference".into()),
        };
        match input {
            Sort::Array(element) => Ok(element.sort()),
            _ => fallback.ok_or_else(|| "array inference resolved to never".into()),
        }
    }
}
