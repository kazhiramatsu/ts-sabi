//! Keep the sound results for the rest of the file when one replacement
//! fails. Only an attempted proof of a positive finding can be dropped.
use super::{classification::Status, scalars, Pair, Relation, Result};
use std::{collections::BTreeMap, fmt::Write};

pub(super) struct Review {
    pub states: Vec<Status>,
    pub additions: Vec<usize>,
}

impl Review {
    pub fn new(pair: &Pair<'_>, hints: &BTreeMap<usize, &str>) -> Self {
        let states = pair
            .old
            .program
            .claims
            .iter()
            .enumerate()
            .map(|(i, (name, _))| {
                if pair
                    .new
                    .index(name)
                    .is_some_and(|j| pair.same_signature(i, j))
                    && !hints.contains_key(&i)
                {
                    Status::Proved
                } else {
                    Status::Refuted
                }
            })
            .collect();
        let mut additions = Vec::new();
        if pair.relation == Relation::Equivalent {
            for (j, (name, _)) in pair.new.program.claims.iter().enumerate() {
                if pair.old.index(name).is_none() {
                    additions.push(j);
                }
            }
        }
        Self { states, additions }
    }

    pub fn failed(&self) -> bool {
        !self.additions.is_empty() || self.states.contains(&Status::Refuted)
    }

    fn verdict(&self, pair: &Pair<'_>, reverse: bool, idx: usize) -> (Status, Option<usize>) {
        if reverse {
            let name = &pair.new.program.claims[idx].0;
            let found = pair.old.index(name);
            (found.map_or(Status::Refuted, |i| self.states[i]), found)
        } else {
            let name = &pair.old.program.claims[idx].0;
            (self.states[idx], pair.new.index(name))
        }
    }

    fn emit(
        &self,
        pair: &Pair<'_>,
        code: &mut String,
        audits: &mut Vec<String>,
        reverse: bool,
    ) -> Result<()> {
        let (side, target, from, to) = if reverse {
            (pair.new, pair.old, "after", "before")
        } else {
            (pair.old, pair.new, "before", "after")
        };
        let criterion = match pair.relation {
            Relation::Equivalent => ".behavior",
            Relation::Refinement => ".contract",
        };
        let mut rows = String::new();
        let mut laws = String::new();
        for (idx, (name, entry)) in side.program.claims.iter().enumerate() {
            let (status, found) = self.verdict(pair, reverse, idx);
            let task = entry.task();
            let n = scalars(name);
            let (tag, neg) = match status {
                Status::Unknown => {
                    writeln!(rows, "  ⟨{task}, .unknown⟩,")?;
                    laws.push_str("trivial, ");
                    continue;
                }
                Status::Proved => ("proved", ""),
                Status::Refuted => ("refuted", "¬ "),
            };
            writeln!(rows, "  ⟨{task}, .{tag}⟩,")?;
            let proof = format!("{from}_review{idx}");
            write!(laws, "{proof}, ")?;
            writeln!(
                code,
                "theorem {proof} : {neg}Found {criterion} {from}File {to}File ({task}) := by"
            )?;
            let Some(other) = found else {
                writeln!(
                    code,
                    "  exact missing_name (n := {n:?}) (by decide +kernel) (by decide +kernel)"
                )?;
                continue;
            };
            let other_task = target.program.claims[other].1.task();
            let i = if reverse { other } else { idx };
            writeln!(
                code,
                "  rw [found_iff (c := {criterion}) {from}_verified {to}_verified
    (n := {n:?}) (t := {task}) (u := {other_task}) (by decide +kernel) (by decide +kernel)]"
            )?;
            let law = match (status, pair.relation, reverse) {
                (Status::Proved, Relation::Refinement, _) => format!("retain{i}"),
                (Status::Proved, Relation::Equivalent, false) => format!("agree{i}"),
                (Status::Proved, Relation::Equivalent, true) => format!("Same.symm agree{i}"),
                (Status::Refuted, _, false) => format!("changed{i}"),
                (Status::Refuted, _, true) => format!("fun h => changed{i} (Same.symm h)"),
                _ => return Err("unsupported comparison verdict".into()),
            };
            writeln!(code, "  exact {law}")?;
        }
        writeln!(
            code,
            "def {from}Findings : List Source.Finding := [
{rows}]
theorem {from}_reviewed : Reviewed {criterion} {from}File {to}File {from}Findings :=
  ⟨{from}_verified, {to}_verified, by decide +kernel, {laws}trivial⟩
theorem {from}_finding {{d : Coverage.Decl}} (member : d ∈ {from}File.ds) :
    ∃ r ∈ {from}Findings, d.id ∈ Coverage.slots r.task ∧ Coverage.Linked {from}File.ds r.task ∧
      Judged {criterion} {from}File {to}File r ∧
      ∀ other ∈ {from}Findings, d.id ∈ Coverage.slots other.task → other = r :=
  {from}_reviewed.each member"
        )?;
        audits.extend([format!("{from}_reviewed"), format!("{from}_finding")]);
        Ok(())
    }

    pub fn conclude(
        &self,
        pair: &Pair<'_>,
        code: &mut String,
        audits: &mut Vec<String>,
    ) -> Result<()> {
        self.emit(pair, code, audits, false)?;
        let same = pair.relation == Relation::Equivalent;
        if same {
            self.emit(pair, code, audits, true)?;
        }
        let goal = pair.relation.statement();
        if !self.states.contains(&Status::Unknown) {
            let rest = if same {
                " ∧\n      ∀ r ∈ afterFindings, r.status = .proved"
            } else {
                ""
            };
            let check = if same {
                "equivalence after_reviewed (by decide +kernel) (by decide +kernel)"
            } else {
                "refinement (by decide +kernel)"
            };
            writeln!(
                code,
                "theorem comparison_decided : {goal} ↔
    (∀ r ∈ beforeFindings, r.status = .proved){rest} :=
  before_reviewed.{check}"
            )?;
            audits.push("comparison_decided".to_owned());
        }
        let method = if same {
            "not_equivalent"
        } else {
            "not_refined"
        };
        let (from, task, reverse) =
            if let Some(i) = self.states.iter().position(|s| *s == Status::Refuted) {
                ("before", pair.old.program.claims[i].1.task(), false)
            } else {
                let &j = self
                    .additions
                    .first()
                    .ok_or("missing comparison refutation")?;
                ("after", pair.new.program.claims[j].1.task(), true)
            };
        let negative = pair.relation.negative();
        let hypothesis = if reverse {
            "(Source.Equivalent.symm h)"
        } else {
            "h"
        };
        writeln!(
            code,
            "theorem {negative} : ¬ {goal} := by
  have bad : (⟨{task}, .refuted⟩ : Source.Finding) ∈ {from}Findings := by decide +kernel
  intro h
  exact {from}_reviewed.{method} bad rfl {hypothesis}"
        )?;
        audits.push(negative.to_owned());
        Ok(())
    }
}
