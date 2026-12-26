//! String search starts at an absolute UTF-16 position. A negative
//! position clamps to zero, and an empty pattern can match at the end.
use super::{Locals, Lower, NodeId, Result, Sort, Term, UNDEFINED};

impl Lower<'_> {
    // lastIndexOf converts NaN to the last possible start. The shared
    // slice and indexOf conversion would have turned it into zero.
    fn last_offset(&mut self, position: Option<NodeId>, env: &Locals) -> Result<String> {
        let Some(id) = position else {
            return Ok("(Term.ret Offset.above)".into());
        };
        let value = self.expr(Some(id), env)?;
        match value.0 {
            Sort::Number => Ok(format!("(Term.unary {} JSNumber.lastOffset)", value.1)),
            Sort::Union(UNDEFINED) => {
                Ok(format!("(Term.unary {} (fun _ => Offset.above))", value.1))
            }
            _ => Err("expected a number or undefined position".into()),
        }
    }

    pub(super) fn text_search(
        &mut self,
        input: Term,
        name: &str,
        args: &[NodeId],
        env: &Locals,
    ) -> Result<Term> {
        let (needle, position) = match *args {
            [needle] => (needle, None),
            [needle, offset] => (needle, Some(offset)),
            _ => return Err(format!("{name} requires a string and an optional position")),
        };
        let value = self.expr(Some(needle), env)?.expect(Sort::Text)?;
        if name == "includes" && position.is_none() {
            return Ok(Term(
                Sort::Bool,
                format!("(Term.binary {} {value} JSText.includes)", input.1),
            ));
        }
        if name == "lastIndexOf" {
            let start = self.last_offset(position, env)?;
            return Ok(Term(
                Sort::Number,
                format!("(Term.textLastIndexOf {} {value} {start})", input.1),
            ));
        }
        // An explicit undefined endPosition uses the entire string.
        let (result, op, fallback) = match name {
            "includes" => (Sort::Bool, "textIncludes", "(Offset.integer 0)"),
            "indexOf" => (Sort::Number, "textIndexOf", "(Offset.integer 0)"),
            "startsWith" => (Sort::Bool, "textStartsWith", "(Offset.integer 0)"),
            "endsWith" => (Sort::Bool, "textEndsWith", "Offset.above"),
            _ => return Err(format!("unsupported text search {name}")),
        };
        let start = self.offset(position, env, fallback)?;
        Ok(Term(
            result,
            format!("(Term.{op} {} {value} {start})", input.1),
        ))
    }
}
