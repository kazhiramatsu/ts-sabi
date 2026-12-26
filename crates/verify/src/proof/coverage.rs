//! Check that the contract list covers the entire source file, then state
//! a separate theorem about the exact subset read by Lean independently.
use super::{Obligation, Program, Result};
use std::fmt::Write;

impl Obligation {
    pub(super) fn task(&self) -> String {
        match self {
            Self::Guard(id) => format!(".guard {id}"),
            Self::Function {
                implementation,
                contract,
                ..
            } => format!(".pair {implementation} {contract}"),
        }
    }
}

pub(super) fn emit(
    text: &mut String,
    program: &Program,
    translated: &[String],
) -> Result<Vec<usize>> {
    let mut tasks = Vec::new();
    let mut interpreted = Vec::new();
    text.push_str("-- end obligation\ndef obligations : List Coverage.Claim := [\n");
    for (i, (name, claim)) in program.claims.iter().enumerate() {
        let task = claim.task();
        writeln!(text, "  ⟨{task}, spec{i}⟩,")?;
        if !translated.contains(name) {
            tasks.push(task);
            interpreted.push(i);
        }
    }
    text.push_str("]\n\
        theorem coverage : Coverage.Covered declarations (obligations.map Coverage.Claim.task) := by decide +kernel\n\
        theorem pairing : Source.tasks declarations = obligations.map Coverage.Claim.task := by decide +kernel\n\
        structure FileCorrect : Prop where
  bindings : Source.Reflects sourceText declarations
  strings : Source.strings sourceText = some quotedValues
  integers : Source.integers sourceText = some integerValues
  numbers : Source.numerals sourceText = some numberValues
  references : Source.callsMatch sourceText declarations calls = true
  graph : Calls.Valid declarations calls
  verified : Coverage.Correct declarations obligations\n");
    writeln!(
        text,
        "def directTasks : List Coverage.Task := [{}]
theorem source_tasks : Source.interpretedTasks sourceText = some directTasks :=
  (Source.interpreted_eq canonical source_library source_available).trans (by decide +kernel)",
        tasks.join(", ")
    )?;
    if translated.is_empty() {
        text.push_str("theorem aligned : Source.Aligned sourceText declarations obligations := ⟨");
        for i in &interpreted {
            write!(text, "aligned{i}, ")?;
        }
        text.push_str("trivial⟩
theorem complete_iff : FileCorrect ↔ Source.ProgramCorrect sourceText := by
  have source := Source.program_iff canonical pairing aligned
  exact ⟨fun h => source.mp h.verified,
    fun h => ⟨source_bindings, source_strings, source_integers, source_numbers, source_calls, graph_valid, source.mpr h⟩⟩\n");
    } else if !interpreted.is_empty() {
        text.push_str("theorem subset_iff : Source.Laws sourceText declarations directTasks ↔ Source.SubsetCorrect sourceText :=
  Source.subset_iff canonical (by rw [pairing]; exact coverage) source_tasks (by decide +kernel)\n");
    }
    Ok(interpreted)
}

pub(super) fn file_verdict(
    code: &mut String,
    audits: &mut Vec<String>,
    program: &Program,
    first: Option<usize>,
) -> Result<()> {
    let theorem = if let Some(i) = first {
        writeln!(
            code,
            "theorem file_refuted : ¬ FileCorrect := fun h => failed{i} (bridge{i}.mpr h.verified.2{}.1)",
            ".2".repeat(i)
        )?;
        "file_refuted"
    } else {
        code.push_str(
            "theorem file_correct : FileCorrect := ⟨source_bindings, source_strings, source_integers, source_numbers, source_calls, graph_valid, coverage, ",
        );
        for i in 0..program.claims.len() {
            write!(code, "bridge{i}.mp checked{i}, ")?;
        }
        code.push_str(
            "trivial⟩\n\
theorem verified_declarations (d : Coverage.Decl) (hd : d ∈ declarations) :
    ∃ c ∈ obligations, d.id ∈ Coverage.slots c.task ∧ Coverage.Linked declarations c.task ∧ c.law ∧
      ∀ other ∈ obligations, d.id ∈ Coverage.slots other.task → other.task = c.task :=
  Coverage.each_declaration file_correct.verified hd
theorem verified_source (b : Source.Header) (hb : b ∈ (Source.bindings sourceText).getD []) :
    ∃ d ∈ declarations, Source.header d = b ∧
      ∃ c ∈ obligations, d.id ∈ Coverage.slots c.task ∧ Coverage.Linked declarations c.task ∧ c.law ∧
        ∀ other ∈ obligations, d.id ∈ Coverage.slots other.task → other.task = c.task :=
  Source.binding_covered file_correct.bindings file_correct.verified b hb
theorem verified_calls {inner outer : Calls.Frame} (h : Calls.Nested calls inner outer) :
    ∃ c ∈ obligations, inner.id ∈ Coverage.slots c.task ∧ c.law :=
  Calls.verified_callee graph_valid file_correct.verified h
theorem verified_source_calls {inner outer : Calls.Frame}
    (h : Source.SourceCall sourceText declarations inner outer) :
    ∃ c ∈ obligations, inner.id ∈ Coverage.slots c.task ∧ c.law :=
  Source.source_callee graph_valid source_calls file_correct.verified h\n",
        );
        audits.extend([
            "verified_declarations".to_owned(),
            "verified_source".to_owned(),
            "verified_calls".to_owned(),
            "verified_source_calls".to_owned(),
        ]);
        "file_correct"
    };
    audits.push(theorem.to_owned());
    Ok(())
}

pub(super) fn source_verdict(
    code: &mut String,
    audits: &mut Vec<String>,
    interpreted: &[usize],
    hints: &[String],
) -> Result<()> {
    let first = interpreted
        .iter()
        .enumerate()
        .find(|(_, i)| hints[**i] != "ok");
    let proved = hints.iter().all(|h| h == "ok");
    if interpreted.len() == hints.len() {
        audits.push("complete_iff".to_owned());
        if proved {
            code.push_str("theorem source_correct : Source.ProgramCorrect sourceText := complete_iff.mp file_correct
theorem source_results {i j : Nat} (pair : Coverage.Task.pair i j ∈ Source.tasks declarations) :
    Source.Scalar.Total sourceText declarations i j :=
  source_correct.total canonical pair\n");
            audits.push("source_correct".to_owned());
            audits.push("source_results".to_owned());
        } else {
            code.push_str("theorem source_refuted : ¬ Source.ProgramCorrect sourceText := fun h => file_refuted (complete_iff.mpr h)\n");
            audits.push("source_refuted".to_owned());
        }
    } else if !interpreted.is_empty() {
        audits.push("subset_iff".to_owned());
        if proved {
            code.push_str(
                "theorem subset_correct : Source.SubsetCorrect sourceText := subset_iff.mp ⟨",
            );
            for i in interpreted {
                write!(code, "aligned{i}.mp (bridge{i}.mp checked{i}), ")?;
            }
            code.push_str(
                "trivial⟩
theorem subset_results {i j : Nat} (pair : Coverage.Task.pair i j ∈ directTasks) :
    Source.Scalar.Total sourceText declarations i j :=
  subset_correct.total canonical source_tasks pair\n",
            );
            audits.extend(["subset_correct".to_owned(), "subset_results".to_owned()]);
        } else if let Some((pos, i)) = first {
            writeln!(
                code,
                "theorem subset_refuted : ¬ Source.SubsetCorrect sourceText := fun h =>
  failed{i} (bridge{i}.mpr (aligned{i}.mpr (subset_iff.mpr h){}.1))",
                ".2".repeat(pos)
            )?;
            audits.push("subset_refuted".to_owned());
        }
    }
    Ok(())
}
