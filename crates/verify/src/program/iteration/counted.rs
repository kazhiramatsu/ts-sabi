//! Check the structural conditions for a counted while loop. The explicit
//! counter is in scope in the final return, unlike the index of a for.
use super::{binding, ident, required, Header, Lower, NodeFlags, NodeId, Result, K};

pub(super) struct Accumulator {
    pub name: &'static str,
    pub init: NodeId,
    pub header: Header,
    pub ret: NodeId,
    pub is_while: bool,
}

impl Lower<'_> {
    fn loop_binding(&self, node: NodeId) -> Result<(&'static str, NodeId)> {
        let var = required(self.a.node(node).as_variable_statement())?;
        if var.modifiers.is_some() {
            return Err("unexpected modifier on loop initializer".into());
        }
        let (name, init) = binding(self.a, required(var.declaration_list)?, NodeFlags::LET)?;
        Ok((name, required(init)?))
    }

    pub(super) fn loop_condition(&self, id: NodeId) -> Result<(&'static str, &'static str)> {
        let a = self.a;
        let condition = required(a.node(id).as_binary_expression())?;
        let bound = required(
            a.node(required(condition.right)?)
                .as_property_access_expression(),
        )?;
        let array = ident(a, bound.expression)?;
        let index = ident(a, condition.left)?;
        if a.node(required(condition.operator_token)?).kind != K::LessThanToken
            || bound.question_dot_token.is_some()
            || ident(a, bound.name)? != "length"
            || index == array
        {
            return Err("expected index < array.length".into());
        }
        Ok((index, array))
    }

    pub(super) fn accumulator(&self, lines: &[NodeId]) -> Result<Accumulator> {
        let a = self.a;
        match *lines {
            [start, iter, ret] => {
                let (name, init) = self.loop_binding(start)?;
                Ok(Accumulator {
                    name,
                    init,
                    header: self.loop_header(iter)?,
                    ret,
                    is_while: false,
                })
            }
            [first, second, iter, ret] => {
                let stmt = required(a.node(iter).as_while_statement())?;
                let (index, array) = self.loop_condition(required(stmt.expression)?)?;
                let a0 = self.loop_binding(first)?;
                let a1 = self.loop_binding(second)?;
                let ((_, zero), (name, init)) = if index == a0.0 {
                    (a0, a1)
                } else if index == a1.0 {
                    (a1, a0)
                } else {
                    return Err("while counter must be a local let binding".into());
                };
                if self.number_token(zero)? != "0" {
                    return Err("expected a while counter initialized to zero".into());
                }
                let header = Header {
                    item: index,
                    array,
                    statement: required(stmt.statement)?,
                    indexed: true,
                };
                Ok(Accumulator {
                    name,
                    init,
                    header,
                    ret,
                    is_while: true,
                })
            }
            _ => Err("expected initializers, loop and return".into()),
        }
    }

    pub(super) fn while_updates<'a>(
        &self,
        lines: &'a [NodeId],
        index: &str,
    ) -> Result<&'a [NodeId]> {
        let (&last, updates) = lines.split_last().ok_or("missing while increment")?;
        let increment = required(self.a.node(last).as_expression_statement())?;
        if !self.counter_update(required(increment.expression)?, index)? {
            return Err("expected a final unit increment of the while counter".into());
        }
        Ok(updates)
    }
}
