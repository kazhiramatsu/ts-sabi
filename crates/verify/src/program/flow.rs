//! Path-sensitive uses of primitive union locals. The computed masks only
//! suggest projections. Lean validates each suggested subset and also
//! checks the payload on the actual execution path.
use super::unions::{FALSY, TAGS, TRUTHY};
use super::{guard, ident, tag_terms, Locals, Lower, NodeId, Sort, Term, K, NULL, UNDEFINED};

const ALL: u8 = (1 << TAGS.len()) - 1;

struct Observation {
    yes: u8,
    no: u8,
    condition: String,
}

impl Observation {
    fn unknown() -> Self {
        Self {
            yes: ALL,
            no: ALL,
            condition: ".unknown".into(),
        }
    }
    fn test(mask: u8, condition: String) -> Self {
        Self {
            yes: mask,
            no: ALL ^ mask,
            condition,
        }
    }
    fn negate(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
            condition: format!("(.negate {})", self.condition),
        }
    }
    fn join(self, right: Self, and: bool) -> Self {
        let (yes, no, ctor) = if and {
            (self.yes & right.yes, self.no | right.no, "both")
        } else {
            (self.yes | right.yes, self.no & right.no, "either")
        };
        Self {
            yes,
            no,
            condition: format!("(.{ctor} {} {})", self.condition, right.condition),
        }
    }
}

impl Lower<'_> {
    fn observe(&self, test: Option<NodeId>, local: &str, env: &Locals) -> Observation {
        self.observe_known(test, local, env)
            .unwrap_or_else(Observation::unknown)
    }

    fn observe_known(
        &self,
        test: Option<NodeId>,
        local: &str,
        env: &Locals,
    ) -> Option<Observation> {
        let a = self.a;
        let n = a.node(test?);
        if ident(a, test) == Ok(local) {
            return Some(Observation {
                yes: TRUTHY,
                no: FALSY,
                condition: ".truth".into(),
            });
        }
        if let Some(p) = n.as_parenthesized_expression() {
            return self.observe_known(p.expression, local, env);
        }
        if let Some(p) = n.as_prefix_unary_expression() {
            return (p.operator == K::ExclamationToken)
                .then(|| self.observe(p.operand, local, env).negate());
        }
        if let Some(call) = n.as_call_expression() {
            let name = ident(a, call.expression).ok()?;
            let &[arg] = a.node_array(call.arguments?).nodes else {
                return None;
            };
            if env.contains_key(name) || ident(a, Some(arg)).ok()? != local {
                return None;
            }
            if name == "Boolean" && self.unshadowed(env, name) {
                return self.observe_known(Some(arg), local, env);
            }
            let index = self.guards.get(name)?;
            let mask = *self.guard_targets.get(index)?;
            return Some(Observation::test(
                mask,
                format!("(.guard pred{index}.target)"),
            ));
        }
        let e = n.as_binary_expression()?;
        let token = a.node(e.operator_token?).kind;
        if matches!(token, K::AmpersandAmpersandToken | K::BarBarToken) {
            let left = self.observe(e.left, local, env);
            let right = self.observe(e.right, local, env);
            return Some(left.join(right, token == K::AmpersandAmpersandToken));
        }
        let cmp = guard::comparison(
            a,
            e.left?,
            token,
            e.right?,
            self.unshadowed(env, "undefined"),
        )?;
        if ident(a, Some(cmp.operand)).ok()? != local {
            return None;
        }
        let test = match cmp.test {
            guard::Test::TypeOf(tag) => {
                let mask = match tag {
                    "obj" => NULL,
                    "fn" => 0,
                    other => 1 << TAGS.iter().position(|&t| t == other)?,
                };
                Observation::test(mask, format!("(.test .{tag})"))
            }
            guard::Test::Null => Observation::test(NULL, ".null".into()),
            guard::Test::Undefined => Observation::test(UNDEFINED, ".undef".into()),
            guard::Test::Nullish => {
                Observation::test(NULL | UNDEFINED, "(.either .null .undef)".into())
            }
        };
        Some(if cmp.equal { test } else { test.negate() })
    }

    pub(super) fn refine(&self, test: Option<NodeId>, env: &Locals, truth: bool) -> Locals {
        let mut refined = env.clone();
        for (&name, term) in env.iter() {
            if let Sort::Record(id) = term.0 {
                self.records[id].observe(&mut refined, name, self.a, test, truth);
            }
            let Sort::Union(mask) = term.0 else { continue };
            let obs = self.observe(test, name, env);
            let next = mask & if truth { obs.yes } else { obs.no };
            if next == 0 || next == mask {
                continue;
            }
            let checked = format!(
                "(Flow.restrict [{}] [{}] {} {truth} (by decide +kernel) {})",
                tag_terms(mask),
                tag_terms(next),
                obs.condition,
                term.1
            );
            refined.insert(name, Term::from_value(next, checked));
        }
        refined
    }
}
