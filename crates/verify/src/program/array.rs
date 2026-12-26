//! Build dense arrays in source order. Spread accepts only native arrays.
//! Concat sets the final length. Literals define each property individually.
use super::{required, Element, Locals, Lower, NodeId, Result, Sort, Term};

fn singleton(item: String) -> String {
    format!("(Term.unary {item} (fun item => [item]))")
}

fn finish(element: Element, segments: Vec<String>, constructor: &str) -> Term {
    let mut pieces = segments.into_iter();
    let mut joined = pieces
        .next()
        .unwrap_or_else(|| format!("(Term.ret ([] : List ({})))", element.sort().lean()));
    for piece in pieces {
        joined = format!("(Term.append {joined} {piece})");
    }
    Term(
        Sort::Array(element),
        format!("(Term.{constructor} {joined})"),
    )
}

impl Lower<'_> {
    pub(super) fn array(
        &mut self,
        id: NodeId,
        env: &Locals,
        target: Option<Element>,
    ) -> Result<Term> {
        let a = self.a;
        let literal = required(a.node(id).as_array_literal_expression())?;
        let nodes = a.node_array(required(literal.elements)?).nodes;
        let mut element = target;
        let mut pieces = Vec::new();
        for &node in nodes {
            if let Some(spread) = a.node(node).as_spread_element() {
                let Term(Sort::Array(item), value) = self.expr(spread.expression, env)? else {
                    return Err("only readonly arrays may be spread".into());
                };
                if *element.get_or_insert(item) != item {
                    return Err("wrong element type in array spread".into());
                }
                pieces.push(value);
            } else {
                let item = match element {
                    Some(ty) => self.targeted(Some(node), env, ty.sort())?,
                    None => {
                        let value = self.expr(Some(node), env)?;
                        element = Some(Element::from_sort(value.0)?);
                        value.1
                    }
                };
                pieces.push(singleton(item));
            }
        }
        Ok(finish(
            element.ok_or("empty array needs a result or parameter type")?,
            pieces,
            "arrayLiteral",
        ))
    }

    pub(super) fn concat(
        &mut self,
        receiver: Option<NodeId>,
        args: &[NodeId],
        env: &Locals,
    ) -> Result<Term> {
        let input = self.expr(receiver, env)?;
        if input.0 == Sort::Text {
            return self.text_concat(input.1, args, env);
        }
        let Term(Sort::Array(element), xs) = input else {
            return Err("expected a string or readonly array for concat".into());
        };
        let mut pieces = vec![xs];
        for &node in args {
            let value = if self.a.node(node).as_array_literal_expression().is_some() {
                self.array(node, env, Some(element))?
            } else {
                self.expr(Some(node), env)?
            };
            pieces.push(if value.0 == Sort::Array(element) {
                value.1
            } else {
                singleton(value.expect(element.sort())?)
            });
        }
        Ok(finish(element, pieces, "makeArray"))
    }
}
