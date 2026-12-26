//! The strict TypeScript library declarations require a number. Unlike
//! String.at, these methods do not count backwards for negative integers.
use super::{Locals, Lower, NodeId, Result, Sort, Term};

impl Lower<'_> {
    pub(super) fn text_unit(
        &mut self,
        receiver: Term,
        name: &str,
        args: &[NodeId],
        env: &Locals,
    ) -> Result<Term> {
        let [index] = *args else {
            return Err(format!("{name} requires a number position"));
        };
        let input = receiver.expect(Sort::Text)?;
        let position = self.expr(Some(index), env)?.expect(Sort::Number)?;
        if name == "codePointAt" {
            return Term::optional(
                Sort::Number,
                format!("(Term.binary {input} {position} JSText.codePointAt)"),
            );
        }
        let (result, op) = match name {
            "charAt" => (Sort::Text, "JSText.charAt"),
            "charCodeAt" => (Sort::Number, "JSText.charCodeAt"),
            _ => return Err(format!("unsupported string method {name}")),
        };
        Ok(Term(
            result,
            format!("(Term.binary {input} {position} {op})"),
        ))
    }
}
