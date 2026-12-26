//! Symbolic index witnesses for composed dense array edits. The all-zero
//! array with a single marked slot is represented by three numbers.
use super::{integer, natural, Feature, Proposal, Result};
use std::fmt::Write;

fn index(s: &str) -> Result<u32> {
    if !natural(s) {
        return Err("invalid array index".into());
    }
    Ok(s.parse()?)
}

fn failed(answer: &str, code: &mut String, audits: &mut Vec<String>) -> Result<String> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    let [kind, c, n, i, at, v, actual, expected] = fields.as_slice() else {
        return Err("missing array range witness".into());
    };
    let (captured, capture) = match *kind {
        "array" if *c == "0" => (false, String::new()),
        "capture" if integer(c) => (true, format!(", capture {c}n")),
        _ => return Err("invalid array range capture".into()),
    };
    let length = index(n)?;
    if index(i)? >= length
        || index(at)? >= length
        || actual == expected
        || ![v, actual, expected].into_iter().all(|s| integer(s))
    {
        return Err("invalid array range observation".into());
    }
    writeln!(
        code,
        "
theorem array_range_arity : array_range_file.capture.isSome = {captured} := by rfl'

theorem array_range_minimum :
    IndexFailure sourceText emittedText array_range_file ({c}) {n} {i} ∧
    ∀ k, k < {n} → array_range_file.sameAt k :=
  exact_failure (Option.some_get array_range_read).symm (by rfl') (by decide +kernel)

theorem array_range_witness : IndexFailure sourceText emittedText array_range_file ({c}) {n} {i} :=
  array_range_minimum.1

theorem array_range_output :
    array_range_file.marker ({c}) {n} {i} = ⟨{at}, {v}⟩ ∧
    array_range_file.actual ({c}) {n} {i} = {actual} ∧
    array_range_file.wanted ({c}) {n} {i} = {expected} :=
  ⟨by rfl', by rfl', by rfl'⟩

theorem array_range_program : ¬ ProgramCorrect sourceText emittedText :=
  array_range_witness.refutes"
    )?;
    audits.extend(["arity", "minimum", "witness", "output"].map(|s| format!("array_range_{s}")));
    Ok(format!("zero array of length {n} with [{at}] = {v}n{capture}, index {i} returned {actual}n, expected {expected}n, postcondition false"))
}

pub(super) fn verify(
    proposal: &Proposal<'_>,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let answer = proposal.run(
        r#"  let f := array_range_file
  match f.findExact with
  | none => IO.println "none"
  | some (c,n,i) =>
    let m := f.marker c n i
    IO.println (String.intercalate " " [if f.capture.isSome then "capture" else "array",
      toString c, toString n, toString i, toString m.index, toString m.value,
      toString (f.actual c n i), toString (f.wanted c n i)])"#,
    )?;
    writeln!(
        code,
        "
open ECMA.Arrays.Sparse.RangeOps

theorem array_range_execution (xs : List Int) (legal : xs.length < NativeArray.limit) (c : Int) :
    (readTS sourceText).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS emittedText).map (fun target => target.output xs c) :=
  array_range_pair.execution xs legal c"
    )?;
    audits.push("array_range_execution".into());
    if answer.trim() != "none" {
        let display = failed(&answer, code, audits)?;
        return Ok((format!("{name}: counterexample {display}"), 1));
    }
    writeln!(
        code,
        "
theorem array_range_program : ProgramCorrect sourceText emittedText := by
  apply ECMA.Arrays.Sparse.RangeOps.proved_all
  · rfl'
  · decide +kernel"
    )?;
    Ok((format!("{name}: {}", Feature::ArrayRange.note()), 0))
}

#[test]
fn validate_compact_witness_and_both_indices() -> Result<()> {
    let mut code = String::new();
    let mut audits = vec![];
    for bad in [
        "array 1 2 0 1 1 1 0",
        "array 0 2 2 1 1 1 0",
        "array 0 2 1 2 1 1 0",
        "array 0 2 1 0 1 1 1",
        "capture 1 1 0 0 1] 0 1",
        "capture 1 4294967296 1 0 1 1 0",
    ] {
        assert!(failed(bad, &mut code, &mut audits).is_err());
    }
    assert!(code.is_empty() && audits.is_empty());
    failed(
        "capture -2 4294967295 4294967294 0 -1 0 -1",
        &mut code,
        &mut audits,
    )?;
    assert_eq!(audits.len(), 4);
    assert!(code.contains("array_range_file.sameAt k"));
    Ok(())
}
