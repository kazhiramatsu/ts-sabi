//! A disposal error may replace a normal completion, or both errors may
//! survive as a SuppressedError. Check the actual promise settlement for
//! both failures and successful returns.
use super::{integer, literals, natural, Feature, Proposal, Result};
use std::fmt::Write;

fn counterexample(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, kind, y] = fields.as_slice() else {
        return Err("missing disposal observation".into());
    };
    if !integer(x) || !integer(y) {
        return Err("invalid disposal input or value".into());
    }
    let message = if *kind == "returned" {
        writeln!(code,"
theorem resources_output : terminal sourceText emittedText ({x}) = some ({y}) := by rfl'

theorem resources_witness : check sourceText emittedText ({x}) = some false := by rfl'

theorem resources_execution :
    ∃ f, Corresponds sourceText emittedText f ∧ Execution sourceText emittedText f ({x}) (.ok ({y})) ∧
      f.Asserts ({x}) ({y}) false :=
  wrong_result resources_witness resources_output

theorem resources_program : ¬ ProgramCorrect sourceText emittedText :=
  failed_at ({x}) resources_witness")?;
        format!("fulfilled with {y}n, postcondition false")
    } else {
        let (value, message) = match *kind {
            "thrown" => (format!(".prim (.big ({y}))"), format!("rejected with {y}n")),
            "object" if natural(y) => (
                format!(".ref {y}"),
                format!("rejected with object at reference {y}"),
            ),
            _ => return Err("invalid disposal completion".into()),
        };
        writeln!(code,"
theorem resources_output : settlement sourceText emittedText ({x}) = some (.error (.thrown ({value}))) := by rfl'

theorem resources_witness : check sourceText emittedText ({x}) = some false := by rfl'

theorem resources_execution :
    ∃ f, Corresponds sourceText emittedText f ∧ Execution sourceText emittedText f ({x}) (.error (.thrown ({value}))) :=
  (rejected_at resources_output).2

theorem resources_program : ¬ ProgramCorrect sourceText emittedText :=
  (rejected_at resources_output).1")?;
        message
    };
    Ok(Some(format!("({x}n), {message}")))
}

pub(super) fn verify(
    proposal: &Proposal<'_>,
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    writeln!(code, "\nopen ECMA.Resources")?;
    let seeds = literals(source).join(", ");
    let answer = proposal.run(&format!(
        r#"  let seeds : List Int := [{seeds}]
  for x in (seeds ++ seeds.map (fun n => -n)).eraseDups do
    unless resources_file.judge x do
      let result := match resources_file.output x with
        | .ok y => "returned " ++ toString y
        | .error (.thrown (.prim (.big n))) => "thrown " ++ toString n
        | .error (.thrown (.ref r)) => "object " ++ toString r
        | _ => "unsupported"
      IO.println (toString x ++ " " ++ result)
      return
  IO.println "none""#
    ))?;
    if let Some(display) = counterexample(code, &answer)? {
        audits.extend(["output", "witness", "execution"].map(|s| format!("resources_{s}")));
        return Ok((format!("{name}: counterexample {display}"), 1));
    }
    writeln!(
        code,
        "
set_option linter.unusedSimpArgs false in
theorem resources_program : ProgramCorrect sourceText emittedText := by
  apply ECMA.Resources.verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.args,
      Program.observation, Program.cleanup, Program.body, entries, Literal.entry, dispose,
      loop, step, Disposal.flush, Disposal.record, invoke, handlers, Code.call, raised, fail,
      locals, xName, logName, nested_catch, observe_normal, observe_throw,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind"
    )?;
    Ok((format!("{name}: {}", Feature::Resources.note()), 0))
}

#[test]
fn disposal_outputs_validate_the_entire_settlement() -> Result<()> {
    let mut code = String::new();
    for malformed in [
        "0 object -1",
        "0 thrown 0]",
        "0 returned",
        "-0 thrown 0",
        "1 unknown 2",
        "1 object 2 0",
    ] {
        assert!(counterexample(&mut code, malformed).is_err());
    }
    assert!(code.is_empty());
    for valid in ["1 returned 0", "-3 thrown -1", "0 object 7"] {
        assert!(counterexample(&mut code, valid)?.is_some());
    }
    Ok(())
}
