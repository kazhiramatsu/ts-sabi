//! Native slicing evaluates the receiver, start and end in that order.
//! An omitted or undefined end is the receiver's length.
use super::{Locals, Lower, NodeId, Result, Sort, Term, UNDEFINED};

impl Lower<'_> {
    pub(super) fn offset(
        &mut self,
        node: Option<NodeId>,
        env: &Locals,
        fallback: &str,
    ) -> Result<String> {
        let Some(id) = node else {
            return Ok(format!("(Term.ret {fallback})"));
        };
        let value = self.expr(Some(id), env)?;
        match value.0 {
            Sort::Number => Ok(format!("(Term.unary {} JSNumber.offset)", value.1)),
            Sort::Union(UNDEFINED) => Ok(format!("(Term.unary {} (fun _ => {fallback}))", value.1)),
            _ => Err("expected a number or undefined offset".into()),
        }
    }

    pub(super) fn slice(
        &mut self,
        input: Term,
        method: &str,
        args: &[NodeId],
        env: &Locals,
    ) -> Result<Term> {
        let op = match (method, input.0) {
            ("slice", Sort::Array(_) | Sort::Text) => "slice",
            ("substring", Sort::Text) => "substring",
            _ => return Err(format!("invalid receiver for {method}")),
        };
        if args.len() > 2 {
            return Err(format!("{method} accepts up to two offsets"));
        }
        let start = self.offset(args.first().copied(), env, "(Offset.integer 0)")?;
        let end = self.offset(args.get(1).copied(), env, "Offset.above")?;
        Ok(Term(
            input.0,
            format!(
                "(Term.bind {} (fun inputSeq => Term.binary {start} {end} (Offset.{op} inputSeq)))",
                input.1
            ),
        ))
    }
}
