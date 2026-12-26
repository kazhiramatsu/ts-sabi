//! Optional, independent checks of the contract itself. A refutation of
//! one goal must never turn into a proof of another open obligation.
use super::{
    classification::{self, Status},
    input_condition, totality, uniqueness, Obligation, Program, Result, Sort, Summary,
};
use crate::program::Element;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
    path::Path,
};

// Specialize the field facts only for record arrays that occur in the
// signatures being checked. The universal proofs hold at every index.
pub(super) fn array_fields(
    code: &mut String,
    audits: &mut Vec<String>,
    p: &Program,
    unique: bool,
) -> Result<()> {
    let mut records = BTreeSet::new();
    let mut outputs = BTreeSet::new();
    for (_, claim) in &p.claims {
        if let Obligation::Function { params, result, .. } = claim {
            for sort in params.iter().chain([result]) {
                if let Sort::Array(Element::Record(id)) = sort {
                    records.insert(*id);
                }
            }
            if let Sort::Array(Element::Record(id)) = result {
                outputs.insert(*id);
            }
        }
    }
    for id in records {
        let mut fields = String::new();
        for (i, total) in p.records[id].total_fields().enumerate() {
            if total {
                writeln!(
                    code,
                    "@[local simp] theorem present{id}_{i} (x : Record{id}) :
    (read{id}_{i} x).out.ok = true := by
  cases x using Record{id}.split <;> rfl"
                )?;
                audits.push(format!("present{id}_{i}"));
            }
            writeln!(
                fields,
                "    (h{i} : (read{id}_{i} x).out.value = (read{id}_{i} y).out.value)"
            )?;
        }
        if unique && outputs.contains(&id) {
            writeln!(
                code,
                "theorem same_record{id} {{x y : Record{id}}}
{fields}    : x = y := by
  cases x using Record{id}.split <;> cases y using Record{id}.split
  all_goals simp at * <;> grind"
            )?;
            audits.push(format!("same_record{id}"));
        }
    }
    Ok(())
}

// The quantified source interpreter keeps refinements such as literal
// membership and valid binary64 ranks. Expose the concrete domain before
// considering the cases of a union so impossible tags close immediately.
pub(super) fn bind(
    binders: &mut String,
    split: &mut String,
    p: &Program,
    name: &str,
    sort: Sort,
) -> Result<()> {
    write!(binders, " {name}")?;
    if input_condition(p, sort, "").is_some() {
        write!(binders, " valid_{name}")?;
    }
    match sort {
        Sort::Record(id) => writeln!(split, "  all_goals cases {name} using Record{id}.split")?,
        Sort::Union(_) => {
            writeln!(
                split,
                "  all_goals simp only [Source.Scalar.Domain.tags] at valid_{name}
  all_goals cases {name}"
            )?;
        }
        Sort::Labels(id) => {
            let labels = vec!["rfl"; p.labels[id].len()].join(" | ");
            writeln!(split, "  all_goals simp only [Source.Scalar.Labels.values, List.mem_cons, List.not_mem_nil, or_false] at valid_{name}
  all_goals rcases valid_{name} with {labels}")?;
        }
        _ => {}
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) enum Goal {
    Unique,
    Total,
}

pub(super) struct Check {
    goal: Goal,
    states: Vec<Status>,
    optional: Range<usize>,
}

impl Check {
    pub(super) fn new(goal: Goal, program: &Program) -> Self {
        Self {
            goal,
            states: vec![Status::Proved; program.claims.len()],
            optional: 0..0,
        }
    }

    pub(super) fn witnesses(
        &mut self,
        code: &mut String,
        audits: &mut Vec<String>,
        program: &Program,
        proposals: &BTreeMap<usize, String>,
        messages: &mut Vec<String>,
    ) -> Result<()> {
        for (&i, keys) in proposals {
            writeln!(code, "-- obligation {i}")?;
            let (proof, message) = match self.goal {
                Goal::Unique => ("ambiguous", uniqueness::ambiguity(code, program, i, keys)?),
                Goal::Total => ("partialPost", totality::fault(code, program, i, keys)?),
            };
            audits.push(format!("{proof}{i}"));
            writeln!(code, "-- end obligation")?;
            messages.push(format!("{}: {message}", program.claims[i].0));
            self.states[i] = Status::Refuted;
        }
        Ok(())
    }

    pub(super) fn emit(
        &mut self,
        code: &mut String,
        audits: &mut Vec<String>,
        program: &Program,
        failed: bool,
    ) -> Result<()> {
        let (name, model) = match self.goal {
            Goal::Unique => ("unique", "UniquelySpecified"),
            Goal::Total => ("total", "TotalSpecifications"),
        };
        if failed {
            writeln!(
                code,
                "theorem source_not_{name} : ¬ Source.{model} sourceText :=
  fun h => source_refuted h.1.1"
            )?;
            audits.push(format!("source_not_{name}"));
            return Ok(());
        }
        let start = code.len();
        for (i, &status) in self.states.iter().enumerate() {
            if status != Status::Proved {
                continue;
            }
            writeln!(code, "-- obligation {i}")?;
            match self.goal {
                Goal::Unique => uniqueness::prove(code, program, i)?,
                Goal::Total => totality::prove(code, program, i)?,
            }
            writeln!(code, "-- end obligation")?;
            audits.push(format!("{name}{i}"));
        }
        self.optional = start..code.len();
        let mut laws = String::new();
        writeln!(code, "def {name}Findings : List Source.Finding := [")?;
        for (i, status) in self.states.iter().enumerate() {
            let task = program.claims[i].1.task();
            let label = match status {
                Status::Proved => {
                    write!(laws, "{name}{i}, ")?;
                    "proved"
                }
                Status::Refuted => {
                    let witness = match self.goal {
                        Goal::Unique => "ambiguous",
                        Goal::Total => "partialPost",
                    };
                    write!(laws, "{witness}{i}.refutes, ")?;
                    "refuted"
                }
                Status::Unknown => {
                    laws.push_str("trivial, ");
                    "unknown"
                }
            };
            writeln!(code, "  ⟨{task}, .{label}⟩,")?;
        }
        writeln!(
            code,
            "]
theorem {name}_audit : Source.SpecAudit .{name} sourceText {name}Findings :=
  ⟨source_typed, declarations, canonical, pairing, {laws}trivial⟩
theorem {name}_entry {{d : Coverage.Decl}} (member : d ∈ declarations) :
    ∃ r ∈ {name}Findings, d.id ∈ Coverage.slots r.task ∧ Coverage.Linked declarations r.task ∧
      Source.SpecGoal.finding .{name} sourceText declarations r ∧
      ∀ other ∈ {name}Findings, d.id ∈ Coverage.slots other.task → other = r :=
  {name}_audit.each canonical member"
        )?;
        audits.extend([format!("{name}_audit"), format!("{name}_entry")]);
        if !self.states.contains(&Status::Unknown) {
            writeln!(
                code,
                "theorem {name}_decided :
    Source.{model} sourceText ↔ ∀ r ∈ {name}Findings, r.status = .proved :=
  {name}_audit.decided (by decide +kernel)"
            )?;
            audits.push(format!("{name}_decided"));
        }
        if let Some(i) = self.states.iter().position(|s| *s == Status::Refuted) {
            let task = program.claims[i].1.task();
            writeln!(
                code,
                "theorem source_not_{name} : ¬ Source.{model} sourceText :=
  {name}_audit.refutes (task := {task}) (by decide +kernel)"
            )?;
            audits.push(format!("source_not_{name}"));
        } else if self.proved() {
            writeln!(
                code,
                "theorem source_{name} : Source.{model} sourceText :=
  {name}_audit.proves (by decide +kernel)"
            )?;
            audits.push(format!("source_{name}"));
            match self.goal {
                Goal::Unique => uniqueness::consequences(code, audits),
                Goal::Total => totality::consequences(code, audits),
            }
        }
        Ok(())
    }

    pub(super) fn inconclusive(&mut self, path: &Path, code: &str, error: &str) -> bool {
        classification::inconclusive(path, code, self.optional.clone(), error, &mut self.states)
    }

    pub(super) fn refuted(&self, i: usize) -> bool {
        self.states[i] == Status::Refuted
    }

    pub(super) fn proved(&self) -> bool {
        self.states.iter().all(|s| *s == Status::Proved)
    }

    pub(super) fn summarize(&self, program: &Program, messages: &mut Vec<String>) -> Summary {
        let mut count = Summary::default();
        for (i, status) in self.states.iter().enumerate() {
            let text = match status {
                Status::Proved => match self.goal {
                    Goal::Unique => "unique result proved",
                    Goal::Total => "specification total",
                },
                Status::Unknown => {
                    count.unknown += 1;
                    match self.goal {
                        Goal::Unique => "uniqueness unknown",
                        Goal::Total => "specification totality unknown",
                    }
                }
                Status::Refuted => {
                    count.refuted += 1;
                    continue;
                }
            };
            messages.push(format!("{}: {text}", program.claims[i].0));
        }
        count
    }
}
