//! The optional rejection contract has the same input tuple as the
//! fulfillment contract. The final promise state chooses which is checked.
use super::{integer, literals, Feature, Proposal, Result};
use std::fmt::Write;

fn counterexample(answer: &str, code: &mut String) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [kind, n, args @ ..] = fields.as_slice() else {
        return Err("missing async completion".into());
    };
    if !fields[1..].iter().all(|item| integer(item)) {
        return Err("invalid async observation".into());
    }
    let inputs = format!("[{}]", args.join(", "));
    let (state, test, proof, reason) = match *kind {
        "returned" => (
            format!(".fulfilled (.big ({n}))"),
            format!("f.post.Checks {inputs} ({n}) false"),
            "wrong_result",
            format!("fulfilled with {n}n, postcondition false"),
        ),
        "raised" => (
            format!(".rejected (.thrown (.big ({n})))"),
            format!(
                "(f.onReject = none ∨ ∃ a, f.onReject = some a ∧ a.Checks {inputs} ({n}) false)"
            ),
            "wrong_rejection",
            format!("rejected with {n}n, rejection contract violated"),
        ),
        _ => return Err("unrecognized async completion".into()),
    };
    writeln!(code, "
theorem async_spec_witness : check sourceText emittedText {inputs} = some false := by rfl'

theorem async_spec_output : terminal sourceText emittedText {inputs} = some (.{kind} ({n})) := by rfl'

theorem async_spec_execution (host : ECMA.Promises.Host) :
    ∃ f jobs t, Corresponds sourceText emittedText f ∧
      Execution sourceText emittedText f {inputs} host jobs t (.{kind} ({n})) ∧
      t.world.promises 1 = some ({state}) ∧ {test} :=
  {proof} async_spec_witness async_spec_output host

theorem async_spec_program : ¬ ProgramCorrect sourceText emittedText :=
  failed_at {inputs} async_spec_witness")?;
    let args = args
        .iter()
        .map(|x| format!("{x}n"))
        .collect::<Vec<_>>()
        .join(", ");
    Ok(Some(format!("({args}), {reason}")))
}

pub(super) fn probe(proposal: &Proposal<'_>, source: &str, inspect: &str) -> Result<String> {
    let values = literals(source).join(", ");
    let prefix = proposal.feature.label();

    // Avoid a Cartesian product for high arities. A miss only chooses the
    // universal proof tactic, and never establishes a successful verdict.
    proposal.run(&format!(
        r#"  let f := {prefix}_file
  let arity := f.params.length
  let indices := List.range arity
  let baseline := List.replicate arity (0 : Int)
  let seeds : List Int := [{values}]
  let steps := indices.map (fun i => Int.ofNat i)
  let initial := [baseline, steps, steps.reverse]
  let inputs := initial ++ ((seeds ++ seeds.map (fun n => -n)).eraseDups.flatMap fun v =>
    List.replicate arity v :: (indices.take 16).map (fun i => baseline.set i v))
  for xs in inputs do
{inspect}
      IO.println (String.intercalate " " (status :: xs.map toString))
      return
  IO.println "none""#
    ))
}

pub(super) fn verify(
    proposal: &Proposal<'_>,
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    writeln!(code, "\nopen ECMA.AsyncFunctions.Contracts")?;
    let answer = probe(
        proposal,
        source,
        r#"    unless f.judge xs do
      let status := match f.output xs with
        | .returned y => "returned " ++ toString y
        | .raised y => "raised " ++ toString y
        | .normal => "unsupported""#,
    )?;
    if let Some(observation) = counterexample(&answer, code)? {
        audits.extend(["witness", "output", "execution"].map(|key| format!("async_spec_{key}")));
        return Ok((format!("{name}: counterexample {observation}"), 1));
    }
    writeln!(code,"
set_option linter.unusedSimpArgs false in
theorem async_spec_program : ProgramCorrect sourceText emittedText := by
  apply ECMA.AsyncFunctions.Contracts.verify
  · rfl'
  all_goals
    simp [Inputs]
    intros
    simp [Source.letters, Numeral.digit,
      File.judge, File.output, File.locals, Assertion.args, Assertion.eval, ECMA.Effect.fromSnapshot,
      ECMA.AsyncFunctions.Code.eval, ECMA.AsyncFunctions.Operand.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Exit.thenDo, ECMA.AsyncFunctions.Exit.recover,
      Option.any, List.lookup_cons, ECMA.Effect.put] <;> grind")?;
    Ok((format!("{name}: {}", Feature::AsyncSpec.note()), 0))
}

#[test]
fn settlement_requires_an_exact_signed_argument_list_and_a_real_completion() -> Result<()> {
    let mut code = String::new();
    assert_eq!(
        counterexample("returned -1", &mut code)?.as_deref(),
        Some("(), fulfilled with -1n, postcondition false")
    );
    assert_eq!(
        counterexample("raised 0 3 4", &mut code)?.as_deref(),
        Some("(3n, 4n), rejected with 0n, rejection contract violated")
    );
    for bad in [
        "returned",
        "raised 1 0 -0",
        "returned -1 2*3",
        "normal 0",
        "executed 0 1 2",
    ] {
        assert!(counterexample(bad, &mut code).is_err());
    }
    Ok(())
}
