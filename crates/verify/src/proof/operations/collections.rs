//! Ordered collection results, and optional whole-domain length contracts.
//! A failed comparison is replayed on a concrete receiver in both readers.
use super::{natural, Feature, Proposal, Result};
use std::fmt::Write;

fn counts(answer: &str) -> Result<Option<[&str; 3]>> {
    let parts = answer.split_ascii_whitespace().collect::<Vec<_>>();
    match parts.as_slice() {
        ["none"] => Ok(None),
        [a, b, c] if parts.iter().all(|s| natural(s)) => Ok(Some([a, b, c])),
        _ => Err("invalid collection size witness".into()),
    }
}

pub(super) fn verify(
    feature: Feature,
    proposal: &Proposal<'_>,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let specified = feature == Feature::CollectionSpec;
    writeln!(
        code,
        "
open ECMA.Objects.Collections

theorem collection_specified : collection_file.contract.isSome = {specified} := by rfl'"
    )?;
    audits.push("collection_specified".into());
    if specified {
        let answer = proposal.run(
            r#"  match collection_file.counterexample with
  | none => IO.println "none"
  | some c => IO.println (toString c.own ++ " " ++ toString c.all ++ " " ++ toString c.result)"#,
        )?;
        if let Some([own, all, result]) = counts(&answer)? {
            writeln!(
                code,
                "
def collection_counts : Counts := ⟨{own}, {all}, {result}⟩

theorem collection_witness : collection_file.counterexample = some collection_counts := by rfl'

theorem collection_output (h : ECMA.Objects.Hooks) :
    let s := Witness.heap collection_file.op collection_counts
    ∃ out events,
      runFile (readTS sourceText) collection_file.name h 2 0 s = some ⟨s, .ok out, events⟩ ∧
      runFile (readJS emittedText) collection_file.name h 2 0 s = some ⟨s, .ok out, events⟩ ∧
      counts (s 0) out = collection_counts ∧
      collection_file.holds (counts (s 0) out) = false :=
  collection_pair.counterexample collection_witness h

theorem collection_program : ¬ ProgramCorrect sourceText emittedText := by
  intro ok
  have accepted := program_iff.mpr ok
  exact Bool.noConfusion (show false = true from accepted)"
            )?;
            audits.extend(["collection_witness".into(), "collection_output".into()]);
            return Ok((format!("{name}: counterexample (Object.keys length {own}, Reflect.ownKeys length {all}), result length {result}, postcondition false"),1));
        }
    }
    writeln!(
        code,
        "
theorem collection_program : ProgramCorrect sourceText emittedText :=
  collection_pair.correct (by rfl')"
    )?;
    Ok((format!("{name}: {}", feature.note()), 0))
}

#[test]
fn only_canonical_natural_count_triples_enter_the_certificate() -> Result<()> {
    assert_eq!(counts("0 1 1\n")?, Some(["0", "1", "1"]));
    assert!(counts("none\n")?.is_none());
    for bad in [
        "", "0 1", "0 1 1 1", "00 1 0", "0 +1 1", "0 -1 0", "none 1", "0 1 x",
    ] {
        assert!(counts(bad).is_err());
    }
    Ok(())
}
