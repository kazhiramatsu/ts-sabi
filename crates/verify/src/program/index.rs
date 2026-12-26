//! Data-property reads, exact array indices and length comparisons. JavaScript
//! array lengths are integers in [0, 2^32 - 1], so these operations never
//! require floating-point rounding.
use super::{ident, required, Locals, Lower, NodeFlags, NodeId, Result, Sort, Term, K};

impl Lower<'_> {
    // Only original decimal integers take the Nat shortcut. Rounded
    // tokens such as 1e-500 must follow the ordinary binary64 proof.
    fn index(&self, expr: Option<NodeId>) -> Option<u32> {
        self.number_token(expr?).ok()?.parse().ok()
    }

    pub(super) fn access(&mut self, id: NodeId, env: &Locals) -> Result<Term> {
        let a = self.a;
        let access = required(a.node(id).as_element_access_expression())?;
        if access.question_dot_token.is_some() {
            return Err("optional indexing is unsupported".into());
        }
        if let Some((array, index, element)) = env.current {
            if ident(a, access.expression) == Ok(array)
                && ident(a, access.argument_expression) == Ok(index)
            {
                return Ok(Term::ret(element.sort(), "item".into()));
            }
        }
        let input = self.expr(access.expression, env)?;
        let key = a.node(required(access.argument_expression)?);
        if let Sort::Record(schema) = input.0 {
            let record = &self.records[schema];
            if let Some(literal) = key.as_string_literal() {
                let name = String::from_utf16(&a.text_js(literal.text).to_utf16())
                    .map_err(|_| "invalid record field name")?;
                let (index, sort) = record.property(&name)?;
                let value = Term(
                    sort,
                    format!("(Term.bind {} read{schema}_{index})", input.1),
                );
                return Ok(record.narrow_field(env, a, access.expression, &name, value));
            }
            let mask = record.index_mask()?;
            let argument = self
                .expr(access.argument_expression, env)?
                .expect(Sort::Text)?;
            return Ok(Term::from_value(mask, format!(
                "(Term.bind {} (fun row => Term.bind {argument} (Source.Scalar.atKey layout{schema} row)))",
                input.1
            )));
        }
        let position = ident(a, access.argument_expression)
            .ok()
            .and_then(|name| self.position(name));
        let value = if let Some(pos) = position {
            format!("(Term.atIndex {} {pos})", input.1)
        } else if let Some(k) = self.index(access.argument_expression) {
            format!("(Term.atIndex {} {k})", input.1)
        } else if let Some(k) = self.end_offset(
            access.expression,
            key.as_binary_expression().and_then(|b| {
                (a.node(b.operator_token?).kind == K::MinusToken).then_some((b.left, b.right))
            }),
        ) {
            format!("(Term.fromEnd {} {k})", input.1)
        } else {
            let i = self
                .expr(access.argument_expression, env)?
                .expect(Sort::Number)?;
            format!("(Term.byNumber {} {i})", input.1)
        };
        match input.0 {
            Sort::Array(element) => Ok(Term(element.sort(), value)),
            Sort::Text => Ok(Term(
                Sort::Text,
                format!("(Term.unary {value} JSText.unit)"),
            )),
            _ => Err("expected a readonly array or string".into()),
        }
    }

    fn end_offset(
        &self,
        receiver: Option<NodeId>,
        sub: Option<(Option<NodeId>, Option<NodeId>)>,
    ) -> Option<u32> {
        let a = self.a;
        let (left, right) = sub?;
        let prop = a.node(left?).as_property_access_expression()?;
        if prop.question_dot_token.is_some()
            || ident(a, prop.name).ok()? != "length"
            || ident(a, prop.expression).ok()? != ident(a, receiver).ok()?
        {
            return None;
        }
        self.index(right)
    }

    pub(super) fn length_of(&mut self, node: Option<NodeId>, env: &Locals) -> Result<Option<Term>> {
        let a = self.a;
        let target = a.node(required(node)?);
        // Do not peel the final .length off the short-circuited suffix.
        if NodeFlags::from_bits(target.flags).contains(NodeFlags::OPTIONAL_CHAIN) {
            return Ok(None);
        }
        let Some(prop) = target.as_property_access_expression() else {
            return Ok(None);
        };
        if ident(a, prop.name)? != "length" || prop.question_dot_token.is_some() {
            return Ok(None);
        }
        let value = self.expr(prop.expression, env)?;
        Ok(matches!(value.0, Sort::Array(_) | Sort::Text).then_some(value))
    }

    pub(super) fn length_test(
        &mut self,
        left: Option<NodeId>,
        token: K,
        right: Option<NodeId>,
        env: &Locals,
    ) -> Result<Option<Term>> {
        let (direct, reverse) = match token {
            K::EqualsEqualsEqualsToken => ("=", "="),
            K::ExclamationEqualsEqualsToken => ("≠", "≠"),
            K::LessThanToken => ("<", ">"),
            K::GreaterThanToken => (">", "<"),
            K::LessThanEqualsToken => ("≤", "≥"),
            K::GreaterThanEqualsToken => ("≥", "≤"),
            _ => return Ok(None),
        };
        let arrays = (self.length_of(left, env)?, self.length_of(right, env)?);
        let (seq, other, op, swapped) = match arrays {
            (None, None) => return Ok(None),
            (Some(xs), Some(ys)) => {
                return Ok(Some(Term(
                    Sort::Bool,
                    format!(
                        "(Term.binary {} {} (fun xs ys => decide (xs.length {direct} ys.length)))",
                        xs.1, ys.1
                    ),
                )));
            }
            (Some(xs), None) => (xs.1, right, reverse, true),
            (None, Some(xs)) => (xs.1, left, direct, false),
        };
        // Compare a literal directly as a Nat. For a dynamic key, preserve
        // source evaluation order even when the length is on the left.
        if let Some(k) = self.index(other) {
            return Ok(Some(Term(
                Sort::Bool,
                format!("(Term.unary {seq} (fun xs => decide ({k} {op} xs.length)))"),
            )));
        }
        let i = self.expr(other, env)?.expect(Sort::Number)?;
        let test = match op {
            "<" => "JSNumber.before i xs.length",
            "=" => "JSNumber.equalLength i xs.length",
            "≠" => "!(JSNumber.equalLength i xs.length)",
            "≤" => "JSNumber.before i xs.length || JSNumber.equalLength i xs.length",
            "≥" => "!i.isNaN && !(JSNumber.before i xs.length)",
            ">" => "!i.isNaN && !(JSNumber.before i xs.length || JSNumber.equalLength i xs.length)",
            _ => unreachable!(),
        };
        let call = if swapped {
            format!("(Term.binary {seq} {i} (fun xs i => {test}))")
        } else {
            format!("(Term.binary {i} {seq} (fun i xs => {test}))")
        };
        Ok(Some(Term(Sort::Bool, call)))
    }
}
