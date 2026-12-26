//! Follow only the continuous suffix marked by the parser. A grouped
//! receiver starts a new expression. Each guard binds one evaluated input
//! and includes all remaining keys and method arguments in its continuation.
use super::{
    ident, required, Locals, Lower, NodeFlags, NodeId, Result, Sort, Term, K, NULL, UNDEFINED,
};

impl Term {
    fn text_option(term: String) -> Result<Self> {
        Ok(Self(
            Sort::Union(Sort::Text.mask()? | UNDEFINED),
            format!("(Term.unary {term} Source.Scalar.boxOptionalText)"),
        ))
    }

    pub(super) fn text_at(input: String, position: String) -> Result<Self> {
        Self::text_option(format!(
            "(Term.binary {input} {position} (fun xs i => (Offset.at? xs i.offset).map JSText.unit))"
        ))
    }
}

enum Step {
    Length,
    Index(NodeId),
    Method(&'static str, NodeId),
}

struct Link {
    guard: bool,
    step: Step,
}

impl Lower<'_> {
    pub(super) fn optional_chain(&mut self, mut id: NodeId, env: &Locals) -> Result<Term> {
        let a = self.a;
        let mut suffix = Vec::new();
        loop {
            let node = a.node(id);
            if !NodeFlags::from_bits(node.flags).contains(NodeFlags::OPTIONAL_CHAIN) {
                break;
            }
            if let Some(assertion) = node.as_non_null_expression() {
                id = required(assertion.expression)?;
                continue;
            }
            let (input, guard, step) = match node.kind {
                K::PropertyAccessExpression => {
                    let field = required(node.as_property_access_expression())?;
                    if ident(a, field.name)? != "length" {
                        return Err("expected a string length or a direct method call".into());
                    }
                    (field.expression, field.question_dot_token, Step::Length)
                }
                K::ElementAccessExpression => {
                    let element = required(node.as_element_access_expression())?;
                    (
                        element.expression,
                        element.question_dot_token,
                        Step::Index(required(element.argument_expression)?),
                    )
                }
                K::CallExpression => {
                    let call = required(node.as_call_expression())?;
                    if call.type_arguments.is_some() {
                        return Err("type arguments in optional calls are unsupported".into());
                    }
                    let Some(method) = a
                        .node(required(call.expression)?)
                        .as_property_access_expression()
                    else {
                        return Err("expected a direct string method in optional call".into());
                    };
                    // The whitelisted methods are always present on strings.
                    // In s.m?.() the property access itself is still strict.
                    (
                        method.expression,
                        method.question_dot_token,
                        Step::Method(ident(a, method.name)?, id),
                    )
                }
                _ => return Err("unsupported optional chain element".into()),
            };
            suffix.push(Link {
                guard: guard.is_some(),
                step,
            });
            id = required(input)?;
        }
        let receiver = self.expr(Some(id), env)?;
        self.chain_suffix(receiver, &suffix, env)
    }

    fn chain_suffix(&mut self, receiver: Term, suffix: &[Link], env: &Locals) -> Result<Term> {
        let Some((link, rest)) = suffix.split_last() else {
            return Ok(receiver);
        };
        if !link.guard {
            let next = self.chain_step(receiver, &link.step, env)?;
            return self.chain_suffix(next, rest, env);
        }
        let value = Term::ret(Sort::Text, "chainValue".into());
        let next = self.chain_step(value, &link.step, env)?;
        let body = self.chain_suffix(next, rest, env)?;
        let input = receiver.1;
        if receiver.0 == Sort::Text {
            return Ok(Term(
                body.0,
                format!("(Term.bind {input} (fun chainValue => {}))", body.1),
            ));
        }
        let text = Sort::Text.mask()?;
        if !matches!(receiver.0, Sort::Union(tags) if tags & !(NULL | UNDEFINED) == text) {
            return Err("optional access requires a string or nullable string".into());
        }
        let mask = body.0.mask()? | UNDEFINED;
        Ok(Term(
            Sort::Union(mask),
            format!(
                "(Source.Scalar.optionalText {input} (fun chainValue => {}))",
                body.boxed()?
            ),
        ))
    }

    fn chain_step(&mut self, receiver: Term, step: &Step, env: &Locals) -> Result<Term> {
        if receiver.0 != Sort::Text {
            return Err("expected a string receiver at each strict chain step".into());
        }
        let input = &receiver.1;
        let (name, call_id) = match *step {
            Step::Length => {
                return Ok(Term(
                    Sort::Number,
                    format!(
                        "(Term.unary {input} (fun xs => JSNumber.fromBig (Int.ofNat xs.length)))"
                    ),
                ))
            }
            Step::Index(key) => {
                let index = self.expr(Some(key), env)?.expect(Sort::Number)?;
                return Term::text_option(format!(
                    "(Term.binary {input} {index} Source.Scalar.unitAtIndex?)"
                ));
            }
            Step::Method(name, id) => (name, id),
        };
        let call = required(self.a.node(call_id).as_call_expression())?;
        let args = self.a.node_array(required(call.arguments)?).nodes;
        match (name, args) {
            ("concat", _) => self.text_concat(receiver.1, args, env),
            ("slice" | "substring", _) => self.slice(receiver, name, args, env),
            ("charAt" | "charCodeAt" | "codePointAt", _) => {
                self.text_unit(receiver, name, args, env)
            }
            ("startsWith" | "endsWith", &[arg]) => {
                let pattern = self.expr(Some(arg), env)?.expect(Sort::Text)?;
                Ok(Term(
                    Sort::Bool,
                    format!("(Term.binary {input} {pattern} JSText.{name})"),
                ))
            }
            ("includes" | "startsWith" | "endsWith" | "indexOf" | "lastIndexOf", _) => {
                self.text_search(receiver, name, args, env)
            }
            ("at", &[arg]) => {
                let index = self.expr(Some(arg), env)?.expect(Sort::Number)?;
                Term::text_at(receiver.1, index)
            }
            _ => Err(format!(
                "unsupported string method in optional chain: {name}"
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::program::translate;

    fn lower(expr: &str, parameter: &str, result: &str) -> Result<String, String> {
        let source = format!(
            "function f(x: {parameter}, i: number): {result} {{ return {expr}; }}
             function f_ensures(x: {parameter}, i: number, result: {result}): boolean {{ return true; }}"
        );
        translate(&source).map(|program| program.definitions)
    }

    #[test]
    fn guards_enclose_every_remaining_link() {
        for (expr, result, guards) in [
            ("x?.length", "number", 1),
            ("x?.slice(i)?.charAt(i)", "string", 1),
            ("x?.slice(i).length", "number", 1),
            ("x?.[i]?.charCodeAt(0)", "number", 2),
            ("x?.at(i)?.[i]", "string", 2),
            ("x?.charAt?.(i).concat('x')", "string", 1),
            ("x?.startsWith?.('x', i)", "boolean", 1),
            ("x?.at(x?.length ?? i)", "string", 2),
            ("(x?.slice(1))?.length", "number", 2),
        ] {
            let definitions = lower(expr, "string | null", &format!("{result} | undefined"))
                .unwrap_or_else(|error| panic!("{expr}: {error}"));
            assert_eq!(
                definitions.matches("Source.Scalar.optionalText ").count(),
                guards,
                "{expr}"
            );
        }
        let definitions = lower("x.at?.(i)", "string", "string | undefined").unwrap();
        assert!(definitions.contains("Source.Scalar.boxOptionalText"));
        assert!(!definitions.contains("Source.Scalar.optionalText "));
    }

    #[test]
    fn strict_or_unrecognized_links_fail_closed() {
        for expr in [
            "(x?.slice(i)).length",
            "(x?.charAt)(i)",
            "x?.unknown(i)",
            "x?.(i)",
            "x?.at(i).length",
            "x.charAt?.(i)",
            "x?.[false]",
            "x?.[i]?.charAt(true)",
            "x?.length?.()",
        ] {
            assert!(
                lower(expr, "string | null", "string | number | undefined").is_err(),
                "{expr}"
            );
        }
        for parameter in [
            "number",
            "boolean | null",
            "string | number",
            "readonly string[]",
        ] {
            assert!(
                lower("x?.length", parameter, "number | undefined").is_err(),
                "{parameter}"
            );
        }
    }

    #[test]
    fn optional_fixtures_lower_to_checked_terms() {
        for (source, expected) in [
            (include_str!("../../../../proofs/textOptional.ts"), 5),
            (include_str!("../../../../proofs/textOptionalFaults.ts"), 2),
        ] {
            let program = translate(source).unwrap();
            assert_eq!(program.claims.len(), expected);
            assert!(program.definitions.contains("Source.Scalar.optionalText"));
            assert!(program.definitions.contains("Source.Scalar.unitAtIndex?"));
        }
    }
}
