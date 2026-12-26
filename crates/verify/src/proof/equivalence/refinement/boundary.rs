//! Symbolic comparisons for specifications that differ only at a native
//! length limit. Search and the certificate use the same typed arguments.
use super::{fault_detail, scalars, Obligation, Pair, Result};
use crate::proof::{
    arguments::{arguments, Argument, Arguments, POST_LIMITS},
    uses,
};
use std::fmt::Write;

struct Case {
    left: usize,
    old: usize,
    right: usize,
    new: usize,
    setup: String,
    row: Arguments,
    value: Argument,
    overflow: Option<&'static str>,
}

impl Case {
    fn new(pair: &Pair<'_>, i: usize, j: usize, tag: &str) -> Result<Option<Self>> {
        let before = pair.old.program;
        let after = pair.new.program;
        let (
            Obligation::Function {
                implementation: left,
                contract: old,
                ..
            },
            Obligation::Function {
                implementation: right,
                contract: new,
                params,
                result,
            },
        ) = (&before.claims[i].1, &after.claims[j].1)
        else {
            return Err("two postconditions required".into());
        };
        let &(_, text, scope) = POST_LIMITS
            .iter()
            .find(|(key, ..)| *key == tag)
            .ok_or("unknown refinement boundary")?;
        let (op, reason) = if text {
            ("Term.concatText", "textCapacity")
        } else {
            ("Term.makeArray", "capacity")
        };
        let overflow = uses(before, *old, op).then_some(reason);
        if overflow.is_none() && !uses(before, *old, ".length") && !uses(after, *new, ".length") {
            return Ok(None);
        }
        let mut sorts = params.clone();
        sorts.push(*result);
        let Some((setup, mut row)) = arguments(after, &sorts, text, scope)? else {
            return Ok(None);
        };
        let value = row.0.pop().ok_or("missing candidate")?;
        Ok(Some(Self {
            left: *left,
            old: *old,
            right: *right,
            new: *new,
            setup,
            row,
            value,
            overflow,
        }))
    }

    fn reason(&self, key: &str) -> Result<(String, &'static str)> {
        if key == "no" {
            Ok((".no".to_owned(), "false"))
        } else if self.overflow == Some(key) {
            Ok((format!("(.fault .{key})"), fault_detail(key)?))
        } else {
            Err("unexpected cause for a refinement boundary".into())
        }
    }

    fn checks(&self, reason: &str) -> Result<String> {
        let (why, _) = self.reason(reason)?;
        let args = self.row.args();
        let value = &self.value.term;
        let old = self.old;
        let new = self.new;
        let failure = if reason == "no" {
            ""
        } else {
            "Outcome.failure, "
        };
        Ok(format!("{}have prior : Source.Comparison.Rejection.check (Original.src{old}{args} {value}) {why} = true := by
  simp [Source.Comparison.Rejection.check, {failure}*] <;> grind
have later : (Replacement.f{new}{args} {value}).ok = true ∧
    (Replacement.f{new}{args} {value}).value = true := by
  simp [*] <;> grind", self.setup))
    }
}

pub(super) fn search(code: &mut String, pair: &Pair<'_>, i: usize, j: usize) -> Result<()> {
    for (tag, ..) in POST_LIMITS {
        let Some(case) = Case::new(pair, i, j, tag)? else {
            continue;
        };
        for reason in std::iter::once("no").chain(case.overflow) {
            let trial = case.checks(reason)?.replace('\n', "\n    ");
            writeln!(
                code,
                "example : True := by
  first
  | {trial}
    trace \"boundaryGap {i} {tag} {reason}\"
    trivial
  | trivial"
            )?;
        }
    }
    Ok(())
}

pub(super) fn witness(
    code: &mut String,
    audits: &mut Vec<String>,
    pair: &Pair<'_>,
    i: usize,
    j: usize,
    tag: &str,
    reason: &str,
) -> Result<String> {
    let case = Case::new(pair, i, j, tag)?.ok_or("invalid refinement boundary")?;
    let (why, detail) = case.reason(reason)?;
    let checks = case.checks(reason)?.replace('\n', "\n  ");
    let Case {
        left,
        old,
        right,
        new,
        value,
        row,
        ..
    } = case;
    let n = scalars(&pair.old.program.claims[i].0);
    let data = row.data();
    let candidate = value.boxed();
    let typed = value.domain();
    let valid = row.proof();
    let args = row.args();
    let term = &value.term;
    writeln!(code, "theorem contract_difference : HasGap beforeFile afterFile {left} {old} {right} {new} {why} := by
  {checks}
  refine ⟨[{data}], ({candidate}), ?_⟩
  exact contract_gap (a := beforeFile) (b := afterFile)
    Original.signature{i}.1 Replacement.signature{j}.1 ({valid}) ({typed} .nil)
    (Original.interpret{old}{args} {term}) (Replacement.interpret{new}{args} {term}) prior later
theorem lost_client_property : ∃ args x r,
    Source.Client.Ensures beforeFile r (observeCall {n:?} args) (fun _ y => y ≠ x) ∧
    ¬ Source.Client.Ensures afterFile r (observeCall {n:?} args) (fun _ y => y ≠ x) :=
  contract_difference.client (n := {n:?}) before_verified after_verified
    (by decide +kernel) (by decide +kernel)")?;
    audits.extend(["contract_difference", "lost_client_property"].map(str::to_owned));
    Ok(format!(
        "new specification accepts {} for ({}), original: {detail}",
        value.shown,
        row.display()
    ))
}
