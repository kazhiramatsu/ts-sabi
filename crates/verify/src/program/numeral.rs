//! The scanner may round a numeric token all the way to zero or infinity.
//! Its cooked value only proposes an encoding. Check the original spelling,
//! occurrence order and nearest binary64 magnitude together in Lean.
use super::{required, BTreeMap, Lower, NodeArena, NodeId, Result, Sort, Term, K};
use std::collections::BTreeSet;
use tsc_syntax::skip_trivia;

pub(super) fn occurrence(a: &NodeArena, id: NodeId, source: &str) -> Result<(Vec<u8>, i64)> {
    let n = a.node(id);
    let literal = required(n.as_numeric_literal())?;
    let start = skip_trivia(source, n.pos as usize);
    let raw = required(source.get(start..n.end as usize))?;
    let rank = required(a.text_str(literal.text))?
        .parse::<f64>()
        .ok()
        .filter(|n| !n.is_nan() && n.is_sign_positive())
        .ok_or("invalid numeric literal")?
        .to_bits() as i64;
    Ok((raw.as_bytes().to_vec(), rank))
}

impl Lower<'_> {
    pub(super) fn number_token(&self, id: NodeId) -> Result<&str> {
        let n = self.a.node(id);
        // A larger expression can end at the same offset as a literal.
        required(n.as_numeric_literal())?;
        let (_, (raw, _)) = self.tokens.numeric.at(n.end)?;
        required(std::str::from_utf8(raw).ok())
    }

    pub(super) fn number(&mut self, id: NodeId) -> Result<Term> {
        let (index, (raw, rank)) = self.tokens.numeric.at(self.a.node(id).end)?;
        let term = format!(
            "(Source.numberLiteral source_numbers {index} {raw:?} {rank} (by decide +kernel))"
        );
        self.numbers.extend([*rank, -*rank]);
        Ok(Term::ret(Sort::Number, term))
    }
}

fn encoding(x: f64) -> String {
    if x.is_nan() {
        return "JSNumber.nan".to_owned();
    }
    if x == 0.0 && x.is_sign_negative() {
        return "JSNumber.negZero".to_owned();
    }
    let rank = x.abs().to_bits() as i64;
    let signed = if x.is_sign_negative() { -rank } else { rank };
    format!("(JSNumber.ord ({signed}))")
}

// A constant arithmetic subexpression can occur in the middle of a
// symbolic expression. Propose a concrete equality for simp rather than
// asking unification to evaluate binary64 rounding under binders. The
// source terms remain unchanged and Lean checks each equality.
#[derive(Default)]
pub(super) struct Reductions {
    values: BTreeMap<NodeId, f64>,
    operators: Vec<NodeId>,
}

impl Reductions {
    pub fn number(&mut self, id: NodeId, rank: i64) {
        self.values.insert(id, f64::from_bits(rank as u64));
    }

    pub fn operator(&mut self, id: NodeId) {
        self.operators.push(id);
    }

    pub fn equations(mut self, a: &NodeArena) -> BTreeSet<String> {
        let mut facts = BTreeSet::new();
        // Reverse preorder visits both child expressions before their parent.
        for id in self.operators.into_iter().rev() {
            let n = a.node(id);
            let lookup = |id: Option<NodeId>| self.values.get(&id?).copied();
            let value = if let Some(p) = n.as_parenthesized_expression() {
                let Some(x) = lookup(p.expression) else {
                    continue;
                };
                x
            } else if let Some(p) = n.as_prefix_unary_expression() {
                let Some(x) = lookup(p.operand) else { continue };
                if p.operator != K::MinusToken {
                    continue;
                }
                -x
            } else if let Some(p) = n.as_binary_expression() {
                let (Some(x), Some(y), Some(op)) =
                    (lookup(p.left), lookup(p.right), p.operator_token)
                else {
                    continue;
                };
                let (name, value) = match a.node(op).kind {
                    K::PlusToken => ("add", x + y),
                    K::MinusToken => ("sub", x - y),
                    K::AsteriskToken => ("mul", x * y),
                    K::SlashToken => ("div", x / y),
                    K::PercentToken => ("rem", x % y),
                    _ => continue,
                };
                facts.insert(format!(
                    "JSNumber.{name} {} {} = {}",
                    encoding(x),
                    encoding(y),
                    encoding(value)
                ));
                value
            } else {
                continue;
            };
            self.values.insert(id, value);
        }
        facts
    }
}
