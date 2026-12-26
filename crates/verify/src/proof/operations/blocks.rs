//! Operational verification of ordinary return, throw and cleanup. Distinguish
//! an uncaught exception in the body from a fault while checking the contract.
use super::{integer, settlement, Feature, Proposal, Result};
use std::fmt::Write;

fn error(x: &str) -> Result<&'static str> {
    Ok(match x {
        "RangeError" => ".rangeError",
        "TypeError" => ".typeError",
        "ReferenceError" => ".referenceError",
        _ => return Err("unknown block error".into()),
    })
}

fn evidence(answer: &str, code: &mut String) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [kind, value, verdict, xs @ ..] = fields.as_slice() else {
        return Err("missing completion observation".into());
    };
    if !xs.iter().all(|x| integer(x)) {
        return Err("invalid block argument".into());
    }
    let (exit, reason) = match *kind {
        "returned" if integer(value) => {
            (format!(".returned ({value})"), format!("returned {value}n"))
        }
        "raised" if integer(value) => (format!(".raised ({value})"), format!("threw {value}n")),
        "error" => (
            format!(".fault {}", error(value)?),
            format!("threw {value}"),
        ),
        "normal" if *value == "-" => (".normal".into(), "missing bigint result".into()),
        _ => return Err("invalid completion".into()),
    };
    let (tested, detail) = match *verdict {
        "false" if matches!(*kind, "returned" | "raised") => {
            (".checked false".into(), "postcondition false".into())
        }
        "unexpected" if *kind != "returned" => {
            (".unexpected".into(), "unexpected completion".into())
        }
        err if matches!(*kind, "returned" | "raised") => (
            format!(".failed {}", error(err)?),
            format!("postcondition threw {err}"),
        ),
        _ => return Err("invalid block verdict".into()),
    };
    let args = format!("[{}]", xs.join(", "));
    writeln!(code,"
def blocks_observation : ECMA.Blocks.Observation := ⟨{exit}, {tested}⟩

theorem blocks_witness : ECMA.Blocks.check sourceText emittedText {args} = some false := by rfl'

theorem blocks_output : blocks_file.observe {args} = some blocks_observation := by rfl'

theorem blocks_execution : ECMA.Blocks.Failure sourceText emittedText blocks_file {args} blocks_observation :=
  blocks_pair.failure blocks_witness blocks_output

theorem blocks_program : ¬ ECMA.Blocks.ProgramCorrect sourceText emittedText :=
  ECMA.Blocks.failed_at {args} blocks_witness")?;
    let args = xs
        .iter()
        .map(|x| format!("{x}n"))
        .collect::<Vec<_>>()
        .join(", ");
    Ok(Some(format!("({args}), {reason}, {detail}")))
}

// Simplify each branch independently before arithmetic reasoning. In
// particular, never evaluate a divisor under the guard excluding that path.
const UNFOLD:&str = "apply_ite, ECMA.Blocks.File.judge, ECMA.Blocks.File.observe, ECMA.Blocks.File.output, ECMA.Blocks.File.names, ECMA.Blocks.File.tested, ECMA.Blocks.Assertion.tested,
      ECMA.Blocks.Assertion.args, ECMA.Effect.evaluate, ECMA.Effect.fromSnapshot, ECMA.Effect.environment,
      ECMA.Effect.put, Source.letters, Numeral.digit,
      ECMA.Blocks.Reader.append, ECMA.Blocks.run, ECMA.Blocks.Resume.runs, ECMA.Blocks.Resume.finish, ECMA.Blocks.act, ECMA.Blocks.Cmd.targets, ECMA.Blocks.Term.expr,
      ECMA.Eval.expr, ECMA.Eval.seq, ECMA.Eval.right, ECMA.binary, ECMA.unary,
      ECMA.strict, ECMA.truthy, ECMA.short, ECMA.bigOp,
      List.lookup_cons";

pub(super) fn verify(
    proposal: &Proposal<'_>,
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let answer = settlement::probe(
        proposal,
        source,
        r#"    if let some obs := f.observe xs then
      if obs.verdict == ECMA.Blocks.Verdict.checked true then continue
      let err : ECMA.Error → String := fun
        | .rangeError => "RangeError"
        | .typeError => "TypeError"
        | .referenceError => "ReferenceError"
      let exit := match obs.exit with
        | .normal => "normal -"
        | .raised x => "raised " ++ toString x
        | .returned x => "returned " ++ toString x
        | .fault e => "error " ++ err e
      let reason := match obs.verdict with
        | .checked _ => "false"
        | .failed e => err e
        | .unexpected => "unexpected"
      let status := exit ++ " " ++ reason"#,
    )?;
    if let Some(observation) = evidence(&answer, code)? {
        audits.extend(["witness", "output", "execution"].map(|k| format!("blocks_{k}")));
        return Ok((format!("{name}: counterexample {observation}"), 1));
    }
    writeln!(
        code,
        "
set_option linter.unusedSimpArgs false in
theorem blocks_program : ECMA.Blocks.ProgramCorrect sourceText emittedText := by
  apply ECMA.Blocks.verify
  · rfl'
  all_goals
    simp [ECMA.Effect.All]
    intros
    simp (config := {{ contextual := true }}) [{UNFOLD}]
    all_goals
      repeat' (split <;> simp_all [{UNFOLD}])
      all_goals grind"
    )?;
    Ok((format!("{name}: {}", Feature::Blocks.note()), 0))
}

#[test]
fn block_failures_keep_the_program_and_assertion_errors_separate() -> Result<()> {
    let mut code = String::new();
    assert_eq!(
        evidence("returned 0 RangeError 0", &mut code)?.as_deref(),
        Some("(0n), returned 0n, postcondition threw RangeError")
    );
    assert_eq!(
        evidence("error RangeError unexpected 0", &mut code)?.as_deref(),
        Some("(0n), threw RangeError, unexpected completion")
    );
    for bad in [
        "error bad unexpected 0",
        "returned 0 unexpected 0",
        "normal - false",
        "raised -0 false 0",
        "returned 1 false (1)",
    ] {
        assert!(evidence(bad, &mut code).is_err());
    }
    Ok(())
}
