//! A generator's first call ignores its argument. The next call supplies
//! `sent`. Certify the terminal result after all intervening yields.
use super::{integer, literals, Feature, Proposal, Result};
use std::fmt::Write;

struct Observation<'a> {
    x: &'a str,
    sent: &'a str,
    reply: String,
    reason: String,
}

fn observation(answer: &str) -> Result<Option<Observation<'_>>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, sent, kind, y] = fields.as_slice() else {
        return Err("missing generator return observation".into());
    };
    if ![x, sent, y].into_iter().all(|s| integer(s)) {
        return Err("invalid generator return witness".into());
    }
    let (reply, reason) = match *kind {
        "returned" => (
            format!(".ok ⟨.big ({y}),true⟩"),
            format!("returned {y}n, postcondition false"),
        ),
        "threw" => (
            format!(".error (.thrown (.big ({y})))"),
            format!("uncaught throw {y}n"),
        ),
        _ => return Err("unexpected generator return observation".into()),
    };
    Ok(Some(Observation {
        x,
        sent,
        reply,
        reason,
    }))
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
    let values = literals(source).join(", ");
    let answer = proposal.run(&format!(
        r#"  let xs : List Int := [{values}]
  let inputs := (xs ++ xs.flatMap fun n => [-n, n+1, -(n+1), n-1, 1-n]).eraseDups
  for x in inputs do
    for sent in inputs do
      if !{prefix}_file.judge x sent then
        let some t := {prefix}_file.output x sent | return ← IO.println "unsupported"
        let obs := match t.exit with
          | .returned (.prim (.big y)) => "returned " ++ toString y
          | .raised (.thrown (.prim (.big y))) => "threw " ++ toString y
          | _ => "unsupported"
        return ← IO.println (toString x ++ " " ++ toString sent ++ " " ++ obs)
  IO.println "none""#
    ))?;
    if let Some(Observation {
        x,
        sent,
        reply,
        reason,
    }) = observation(&answer)?
    {
        writeln!(code,"
theorem {prefix}_witness : {ns}.check sourceText emittedText ({x}) ({sent}) = some false := by rfl'

theorem {prefix}_output : {ns}.terminal sourceText emittedText ({x}) ({sent}) = some ({reply}) := by rfl'

theorem {prefix}_execution : {ns}.Failure sourceText emittedText ({x}) ({sent}) ({reply}) :=
  {ns}.failure_of_terminal {prefix}_witness {prefix}_output

theorem {prefix}_program : ¬ {ns}.ProgramCorrect sourceText emittedText :=
  {ns}.failed_at ({x}) ({sent}) {prefix}_witness")?;
        audits.extend(["witness", "output", "execution"].map(|key| format!("{prefix}_{key}")));
        return Ok((
            format!("{name}: counterexample ({x}n), next({sent}n), {reason}"),
            1,
        ));
    }

    writeln!(code,"
set_option linter.unusedSimpArgs false in
theorem {prefix}_program : {ns}.ProgramCorrect sourceText emittedText := by
  apply {ns}.verify
  · rfl'
  all_goals
    intros
    simp [Source.letters, Numeral.digit,
      ECMA.Generators.Returns.File.judge, ECMA.Generators.Returns.File.tests,
      ECMA.Generators.Returns.File.output, ECMA.Generators.Returns.File.args,
      ECMA.Generators.Returns.summarize, ECMA.Generators.Returns.collect, ECMA.Generators.Returns.Trace.push,
      ECMA.Generators.Code.body, ECMA.Generators.Operand.eval, ECMA.Generators.Arithmetic.eval,
      ECMA.Generators.Body.yield, ECMA.Generators.Body.done, ECMA.Generators.Body.ret, ECMA.Generators.Body.raise,
      ECMA.Generators.Body.branch, ECMA.Generators.Body.followedBy, ECMA.Generators.Body.tryFinally,
      ECMA.Generators.Body.restore, ECMA.Generators.Body.bindExit,
      ECMA.Objects.Val.big, ECMA.Objects.Val.undef, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval,
      Source.Item.named, Option.any, ECMA.Effect.put] <;> grind")?;
    Ok((format!("{name}: {}", feature.note()), 0))
}

#[test]
fn generator_returns_accept_only_signed_decimal_observations() -> Result<()> {
    assert!(observation("none")?.is_none());
    let example = observation("-2 3 returned -42")?.unwrap();
    assert_eq!((example.x, example.sent), ("-2", "3"));
    assert_eq!(example.reason, "returned -42n, postcondition false");
    assert_eq!(
        observation("0 -8 threw 9")?.unwrap().reason,
        "uncaught throw 9n"
    );
    for bad in [
        "0 +1 threw 3",
        "0 1 returned 1+1",
        "0 0 returned -0",
        "1 1 delayed 2",
        "0 0 returned 1 2",
    ] {
        assert!(observation(bad).is_err());
    }
    Ok(())
}
