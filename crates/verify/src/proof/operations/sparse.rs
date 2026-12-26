//! Validate a spread, writes, erases and length changes. Check presence
//! independently of the value read, even when both reads return undefined.
use super::{integer, literals, Feature, Proposal, Result};
use std::fmt::Write;

fn key(k: &str) -> Result<String> {
    Ok(match k {
        "-0" => ".negZero".into(),
        "NaN" => ".nan".into(),
        "0.5" => ".ord 0x3fe0000000000000".into(),
        x if integer(x) && x.parse::<u32>().is_ok() => format!(".fromBig {x}"),
        _ => return Err("invalid sparse observation index".into()),
    })
}

fn output(feature: Feature, answer: &str, code: &mut String) -> Result<Option<String>> {
    let ns = feature.scope();
    let prefix = feature.label();
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [input, index, length, item, xs @ ..] = fields.as_slice() else {
        return Err("missing sparse array observation".into());
    };
    if !integer(input)
        || !super::natural(length)
        || length.parse::<u32>().is_err()
        || xs.len() > 8
        || !xs.iter().all(|x| integer(x))
    {
        return Err("invalid sparse inputs or length".into());
    }
    let k = key(index)?;
    let (slot, own, value) = match *item {
        "hole" => ("none".to_owned(), false, "undefined".to_owned()),
        "undefined" => ("some none".to_owned(), true, "undefined".to_owned()),
        n if integer(n) => (format!("some (some ({n}))"), true, format!("{n}n")),
        _ => return Err("invalid sparse property".into()),
    };
    let arguments = format!("[{}] ({input}) ({k})", xs.join(", "));
    writeln!(
        code,
        "
set_option exponentiation.threshold 4096
theorem {prefix}_output :
    {prefix}_file.output {arguments} = some ⟨{length}, {slot}⟩ := by rfl'

theorem {prefix}_witness :
    {ns}.check sourceText emittedText {arguments} = some false := by rfl'

theorem {prefix}_program : ¬ {ns}.ProgramCorrect sourceText emittedText :=
  {ns}.failed_at {arguments} {prefix}_witness"
    )?;
    let array = super::higher::render(xs);
    Ok(Some(format!("({array}, {input}n, {index}), length {length}, own {own}, value {value}, postcondition false")))
}

pub(super) fn verify(
    feature: Feature,
    proposal: &Proposal<'_>,
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let prefix = feature.label();
    let ns = feature.scope();
    let (edits, extra) = if feature == Feature::ArrayForEach {
        (
            "(f.before ++ f.events.flatMap ECMA.Arrays.Sparse.ForEach.Event.edits)",
            "ECMA.Arrays.Sparse.ForEach.projected,
      ECMA.Arrays.Sparse.ForEach.applyEvents, ECMA.Arrays.Sparse.ForEach.update,
      ECMA.Arrays.Sparse.ForEach.View.at_if,",
        )
    } else {
        ("f.edits", "")
    };
    // When a callback extends the array, inspecting its last edit first
    // usually shows the missing property as well as the length mismatch.
    let (priority, first) = if feature == Feature::ArrayForEach {
        (
            "(edited.getLast?.toList.map (fun (i : Nat) => (toString i,JSNumber.fromBig i))) ++",
            "1, ",
        )
    } else {
        ("", "")
    };
    let values = literals(source).join(", ");
    let answer = proposal.run(&format!(r#"  let f : {ns}.File := {prefix}_file
  let edited : List Nat := {edits}.map fun (e : ECMA.Arrays.Sparse.Edit) => match e with
    | .write n _ | .length n | .erase n => n.val
  let indices : List Nat := ([0,1,2,3,4,5,6,4294967294,4294967295] ++ edited).eraseDups
  let keys : List (String × JSNumber) :=
    {priority} [("-0",JSNumber.negZero),("NaN",JSNumber.nan),("0.5",JSNumber.ord 0x3fe0000000000000)] ++
      indices.map (fun (i : Nat) => (toString i, JSNumber.fromBig i))
  let values : List Int := [{first}{values}]
  for xs in ([[],[0],[1,2],[0,-1,2,0,3],[1,2,3,4,5,6,7,8]] : List (List Int)) do
    for v in (values ++ [-1]).eraseDups do
      for (display,k) in keys do
        unless f.judge xs v k do
          let some o := f.output xs v k | IO.println "unsupported"; return
          let slot := match o.slot with
            | none => "hole"
            | some none => "undefined"
            | some (some n) => toString n
          IO.println (String.intercalate " " ([toString v, display, toString o.length, slot] ++ xs.map toString))
          return
  IO.println "none""#))?;
    writeln!(
        code,
        "
open ECMA.Arrays.Sparse
theorem {prefix}_execution (xs : List Int) (legal : xs.length < NativeArray.limit)
    (v : Int) (i : JSNumber) :
    ({ns}.readTS sourceText).map (fun src => src.typed xs v i) =
    ({ns}.readJS emittedText).bind (fun dst => dst.output xs v i) :=
  {prefix}_pair.execution xs legal v i"
    )?;
    audits.push(format!("{prefix}_execution"));
    if let Some(observation) = output(feature, &answer, code)? {
        audits.extend([format!("{prefix}_witness"), format!("{prefix}_output")]);
        return Ok((format!("{name}: counterexample {observation}"), 1));
    }
    writeln!(
        code,
        "
set_option linter.unusedSimpArgs false in
theorem {prefix}_program : {ns}.ProgramCorrect sourceText emittedText := by
  apply {ns}.verify
  · rfl'
  · intro length key old value bound
    cases key <;> simp [Source.letters, Numeral.digit, Option.guard,
      {ns}.File.symbolic, {extra} initial, observe, Edit.observe, Test.eval, Expected.eval,
      Input.eval, Size.eval, Key.before, Key.bound, maxLength, Observation.has,
      Observation.get, Contract.eval] <;> grind"
    )?;
    Ok((format!("{name}: {}", feature.note()), 0))
}

#[test]
fn sparse_observations_distinguish_holes_from_undefined() -> Result<()> {
    let mut code = String::new();
    let hole = output(Feature::ArraySparse, "0 -0 2 hole", &mut code)?.unwrap();
    let stored = output(Feature::ArraySparse, "0 -0 2 undefined", &mut code)?.unwrap();
    assert!(hole.contains("own false, value undefined"));
    assert!(stored.contains("own true, value undefined"));
    assert!(code.contains(".negZero"));
    for bad in [
        "0 4294967296 2 hole",
        "0 1 4294967296 hole",
        "0 0 0 none",
        "bad 0 0 hole",
        "1 NaN 1 0 -0",
    ] {
        assert!(
            output(Feature::ArraySparse, bad, &mut code).is_err(),
            "{bad}"
        );
    }
    Ok(())
}
