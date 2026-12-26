//! Recognize a well-founded bigint recursion over the nonnegative part of n.
//! The translation never postulates the recursive result. The proof must
//! establish the base contract and preserve it from n - 1 to n.
use super::{ident, required, Locals, Lower, NodeArena, NodeId, Result, Signature, Sort, Term, K};

fn literal(a: &NodeArena, expr: Option<NodeId>, expected: &str) -> Result<()> {
    let digits = super::tokens::bigint(a, required(expr)?)?;
    if expected.strip_suffix('n') != Some(digits.as_str()) {
        return Err(format!("expected {expected}"));
    }
    Ok(())
}

pub(super) fn previous(a: &NodeArena, args: &[NodeId], parameter: &str) -> Result<Term> {
    let &[arg] = args else {
        return Err("expected a single recursive argument".into());
    };
    let diff = required(a.node(arg).as_binary_expression())?;
    if a.node(required(diff.operator_token)?).kind != K::MinusToken
        || ident(a, diff.left)? != parameter
    {
        return Err("recursive argument must be the parameter minus 1n".into());
    }
    literal(a, diff.right, "1n")?;
    Ok(Term(Sort::Big, "previous".into()))
}

impl Lower<'_> {
    pub(super) fn countdown(&mut self, sig: &Signature, env: &Locals) -> Result<String> {
        let a = self.a;
        let &[(param, Sort::Big)] = sig.params.as_slice() else {
            return Err("recursion requires a single bigint parameter".into());
        };
        if sig.result != Sort::Big || self.calls.len() != 1 {
            return Err("expected a bigint result and only direct self-calls".into());
        }
        let statements = required(a.node(sig.body).as_block())?;
        let &[first, last] = a.node_array(required(statements.statements)?).nodes else {
            return Err("expected if (n <= 0n) return base; return step".into());
        };
        let test = required(a.node(first).as_if_statement())?;
        let cond = required(a.node(required(test.expression)?).as_binary_expression())?;
        if test.else_statement.is_some()
            || a.node(required(cond.operator_token)?).kind != K::LessThanEqualsToken
            || ident(a, cond.left)? != param
        {
            return Err("expected the nonpositive base case".into());
        }
        literal(a, cond.right, "0n")?;
        self.calls.clear();
        let base = self.branch(required(test.then_statement)?, env, Sort::Big)?;
        if !self.calls.is_empty() {
            return Err("recursive base case".into());
        }
        let id = sig.index;
        self.recursive = Some((id, param));
        let expr = required(a.node(last).as_return_statement())?;
        let step = self.expr(expr.expression, env)?.expect(Sort::Big)?;
        Ok(format!(
            "@[local simp] def srcBase{id} (v0 : Int) : Term Int := {base}
@[local simp] def srcRecur{id} (v0 : Int) (previous : Term Int) : Term Int := {step}
@[local simp] def base{id} (v0 : Int) := (srcBase{id} v0).out
@[local simp] def recur{id} (v0 : Int) (previous : Outcome Int) :=
  (srcRecur{id} v0 (Term.previous previous)).out
def src{id} (n : Int) := Term.descend srcBase{id} srcRecur{id} n
def f{id} (n : Int) := Outcome.descend base{id} recur{id} n
@[local simp] theorem lower{id} (n : Int) : (src{id} n).out = f{id} n :=
  Term.lower_descend srcBase{id} srcRecur{id} recur{id} (by intros; rfl) n
theorem recurrence{id} (n : Int) (h : 0 < n) :
    f{id} n = recur{id} n (f{id} (n-1)) := Outcome.descend_step _ _ n h\n"
        ))
    }
}
