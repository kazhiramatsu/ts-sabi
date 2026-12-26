//! String-only template substitutions use one concat per hole. All the
//! arguments of an explicit concat call run before its capacity check.
use super::{required, Locals, Lower, NodeId, Result, Sort, Term};

impl Lower<'_> {
    pub(super) fn text_concat(
        &mut self,
        mut first: String,
        args: &[NodeId],
        env: &Locals,
    ) -> Result<Term> {
        if let Some((&last, leading)) = args.split_last() {
            for &arg in leading {
                let part = self.expr(Some(arg), env)?.expect(Sort::Text)?;
                first = format!("(Term.append {first} {part})");
            }
            let part = self.expr(Some(last), env)?.expect(Sort::Text)?;
            first = format!("(Term.concatText {first} {part})");
        }
        Ok(Term(Sort::Text, first))
    }

    pub(super) fn template(&mut self, id: NodeId, env: &Locals, raw: bool) -> Result<Term> {
        let a = self.a;
        let template = required(a.node(id).as_template_expression())?;
        let mut parts = Term::ret(Sort::Text, self.quoted(required(template.head)?)?).1;
        let spans = a.node_array(required(template.template_spans)?).nodes;
        for (index, &id) in spans.iter().enumerate() {
            let span = required(a.node(id).as_template_span())?;
            let value = self.expr(span.expression, env)?;
            if value.0 != Sort::Text {
                return Err("template substitutions must be strings".into());
            }
            let tail = Term::ret(Sort::Text, self.quoted(required(span.literal)?)?).1;
            // The tagged call evaluates all holes before checking capacity.
            let join = if raw && index + 1 < spans.len() {
                "append"
            } else {
                "concatText"
            };
            parts = format!("(Term.{join} (Term.append {parts} {}) {tail})", value.1);
        }
        Ok(Term(Sort::Text, parts))
    }
}

#[cfg(test)]
mod tests {
    use crate::program::translate;

    #[test]
    fn cooked_fragments_and_strings_share_source_order() {
        let source = r#"
            function f(x: string): string {
                return `${x === 'a' ? '\uD800' : '\uDC00'}${x}`.concat(`\${literal}\n`);
            }
            function f_ensures(x: string, result: string): boolean { return true; }
        "#;
        let program = translate(source).unwrap();
        assert_eq!(
            program.quoted,
            vec![
                vec![],
                vec![97],
                vec![0xd800],
                vec![0xdc00],
                vec![],
                vec![],
                "${literal}\n".encode_utf16().collect(),
            ]
        );
    }

    #[test]
    fn string_concat_and_templates_reject_unsupported_conversions() {
        for expr in [
            "`${x.length}`",
            "`${true}`",
            "`${1n}`",
            "`${`${x}`}`",
            "`${({x}).x}`",
            "x.concat(...[x])",
            "x.concat(1)",
            "x.concat(null)",
            "x`${x}`",
            "String.raw`${1n}`",
            "String.raw`${String.raw`x`}`",
            "String.custom`x`",
            "String?.raw`x`",
            "other.String.raw`x`",
        ] {
            let source = format!(
                "function f(x: string): string {{ return {expr}; }}
                 function f_ensures(x: string, result: string): boolean {{ return true; }}"
            );
            assert!(translate(&source).is_err(), "{expr}");
        }
    }

    #[test]
    fn raw_tag_never_uses_a_shadowed_builtin() {
        for decl in [
            "function f(String: string): string { return String.raw`x`; }",
            "function f(x: string): string { const String = x; return String.raw`x`; }",
            "function String(x: string): string { return String.raw`x`; }",
        ] {
            let name = if decl.starts_with("function String(") {
                "String"
            } else {
                "f"
            };
            let source = format!(
                "{decl}\nfunction {name}_ensures(x: string, result: string): boolean {{ return true; }}"
            );
            assert!(translate(&source).is_err(), "{decl}");
        }
    }

    #[test]
    fn string_template_fixtures_lower_to_checked_terms() {
        for (source, expected) in [
            (include_str!("../../../../proofs/textTemplate.ts"), 4),
            (include_str!("../../../../proofs/rawTemplate.ts"), 3),
            (include_str!("../../../../proofs/rawTemplateFault.ts"), 2),
            (include_str!("../../../../proofs/textTemplateFaults.ts"), 3),
        ] {
            let program = translate(source).unwrap();
            assert_eq!(program.claims.len(), expected);
            assert!(program.definitions.contains("Term.concatText"));
            assert!(program.definitions.contains("Term.append"));
        }
    }
}
