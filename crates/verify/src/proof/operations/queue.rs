//! A synchronous wrapper returns the request promises themselves.
//! Its _responses predicate sees the ordered settled observations.
use super::{integer, literals, natural, Feature, Proposal, Result};
use std::fmt::Write;

struct Reply {
    lean: String,
    display: String,
}

fn reply(kind: &str, payload: &str) -> Result<Reply> {
    let (term, value) = match payload {
        "undefined" => ("none".to_owned(), "undefined".to_owned()),
        n if integer(n) => (format!("(some ({n}))"), format!("{n}n")),
        _ => return Err("invalid queued generator response value".into()),
    };
    let (ctor, verb) = match kind {
        "yield" => (".fulfilled false", "yielded"),
        "return" => (".fulfilled true", "returned"),
        "reject" => (".rejected", "rejected with"),
        _ => return Err("invalid queued generator response kind".into()),
    };
    Ok(Reply {
        lean: format!("{ctor} {term}"),
        display: format!("{verb} {value}"),
    })
}

struct Observation<'a> {
    input: &'a str,
    index: &'a str,
    actual: Reply,
    expected: Reply,
}

fn observation(answer: &str) -> Result<Option<Observation<'_>>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [input, index, status, value, promised, wanted] = fields.as_slice() else {
        return Err("missing queued generator response".into());
    };
    if !integer(input) || !natural(index) || index.parse::<u32>().map_or(true, |i| i == u32::MAX) {
        return Err("invalid queued generator input or response index".into());
    }
    let actual = reply(status, value)?;
    let expected = reply(promised, wanted)?;
    if actual.lean == expected.lean {
        return Err("queued generator responses agree".into());
    }
    Ok(Some(Observation {
        input,
        index,
        actual,
        expected,
    }))
}

pub(super) fn verify(
    proposal: &Proposal<'_>,
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let feature = Feature::AsyncQueue;
    let prefix = feature.label();
    let ns = feature.scope();
    let values = literals(source).join(", ");
    let answer = proposal.run(&format!(
        r#"  let xs : List Int := [{values}]
  let inputs := (xs ++ xs.flatMap fun n => [-n,n+1,-(n+1),n-1,1-n]).eraseDups
  let value : Option Int → String
    | none => "undefined"
    | some n => toString n
  let describe : {ns}.Answer → String
    | .fulfilled false v => "yield " ++ value v
    | .fulfilled true v => "return " ++ value v
    | .rejected e => "reject " ++ value e
  for x in inputs do
    let some replies := {prefix}_file.output x | return ← IO.println "unsupported"
    let expected := {prefix}_file.required x
    if replies.length != expected.length then return ← IO.println "unsupported"
    for (a,i) in replies.zipIdx do
      let some b := expected[i]? | return ← IO.println "unsupported"
      if a != b then
        return ← IO.println (toString x ++ " " ++ toString i ++ " " ++ describe a ++ " " ++ describe b)
  IO.println "none""#
    ))?;
    if let Some(obs) = observation(&answer)? {
        let x = obs.input;
        let i = obs.index;
        let a = obs.actual.lean;
        let b = obs.expected.lean;
        writeln!(
            code,
            "
theorem {prefix}_output : {ns}.actual sourceText emittedText ({x}) {i} = some ({a}) := by rfl'

theorem {prefix}_expected : {ns}.claimed sourceText emittedText ({x}) {i} = some ({b}) := by rfl'

theorem {prefix}_witness :
    ∃ f, {ns}.Corresponds sourceText emittedText f ∧
      {ns}.VisibleAt sourceText emittedText f ({x}) {i} ({a}) ∧
      (f.required ({x}))[{i}]? = some ({b}) :=
  ({ns}.wrong_at {prefix}_output {prefix}_expected (by decide)).2

theorem {prefix}_program : ¬ {ns}.ProgramCorrect sourceText emittedText :=
  ({ns}.wrong_at {prefix}_output {prefix}_expected (by decide)).1"
        )?;
        audits.extend(["output", "expected", "witness"].map(|k| format!("{prefix}_{k}")));
        return Ok((
            format!(
                "{name}: counterexample ({x}n), response[{i}] {}, expected {}",
                obs.actual.display, obs.expected.display
            ),
            1,
        ));
    }
    // Prefer definitional equality on simple queues. A symbolic branch
    // can block the next resume, so keep reducing after each case split.
    let reductions = format!(
        "Source.letters, Numeral.digit, {ns}.File.output, {ns}.File.required, {ns}.File.inputs,
        {ns}.environment, {ns}.Call.eval, {ns}.Claim.eval, {ns}.decode, {ns}.readValue,
        ECMA.Generators.drive, ECMA.Generators.resume, ECMA.Generators.enter,
        ECMA.Generators.advance, ECMA.Generators.Segment.step, ECMA.Generators.Batch.push,
        ECMA.Generators.Exit.reply, ECMA.Generators.closed, ECMA.Generators.File.start,
        ECMA.Generators.Code.body, ECMA.Generators.Operand.eval, ECMA.Generators.Arithmetic.eval,
        ECMA.Generators.Body.yield, ECMA.Generators.Body.done, ECMA.Generators.Body.ret,
        ECMA.Generators.Body.raise, ECMA.Generators.Body.branch, ECMA.Generators.Body.followedBy,
        ECMA.Generators.Body.tryFinally, ECMA.Generators.Body.restore, ECMA.Generators.Body.bindExit,
        ECMA.Objects.Val.big, ECMA.Objects.Val.undef, ECMA.Objects.Val.truth, ECMA.truthy,
        ECMA.AsyncFunctions.Arithmetic.eval, Source.Item.named, Option.any, ECMA.Effect.put,
        List.mapM_cons"
    );
    writeln!(
        code,
        "
set_option linter.unusedSimpArgs false in
theorem {prefix}_program : {ns}.ProgramCorrect sourceText emittedText := by
  apply {ns}.verify
  · rfl'
  · intro x
    rw [{ns}.File.judge,decide_eq_true_eq]
    first
    | rfl'
    | simp [{reductions}]
      all_goals
        repeat' (split <;> simp [*, {reductions}])
      all_goals grind"
    )?;
    Ok((format!("{name}: {}", feature.note()), 0))
}

#[test]
fn queue_witness_checks_status_index_and_values() -> Result<()> {
    assert!(observation("none")?.is_none());
    let obs = observation("-2 1 yield 1 return 2")?.unwrap();
    assert_eq!((obs.input, obs.index), ("-2", "1"));
    assert_eq!(obs.actual.lean, ".fulfilled false (some (1))");
    assert_eq!(obs.expected.display, "returned 2n");
    let obs = observation("0 0 reject -1 return undefined")?.unwrap();
    assert_eq!(obs.actual.display, "rejected with -1n");
    assert_eq!(obs.expected.lean, ".fulfilled true none");
    for bad in [
        "0 0 yield 0 yield 0",
        "0 -1 yield 0 return 0",
        "0 4294967295 yield 0 return 0",
        "0 01 yield 0 return 0",
        "0 0 pending 0 return 0",
        "0 0 reject 1 return 0 1",
        "0 0 yield +1 return 0",
        "0 0 yield 0 return -0",
        "0 0 yield 0 return x",
        "-0 0 yield 0 return 0",
    ] {
        assert!(observation(bad).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
fn async_queue_dispatch_distinguishes_promises_from_responses() -> Result<()> {
    let source = include_str!("../../../../../proofs/async/queuedReturn.ts");
    let file = super::program::parse_checked(source)?;
    let (mode, names) = Feature::contract(&file).ok_or("missing queued generator contract")?;
    assert_eq!(mode, Feature::AsyncQueue);
    assert_eq!(names, ["queuedReturn"]);
    for bad in [
        source.replace("_responses", "_ensures"),
        source.replace("async function*", "function*"),
        source.replace("export function", "export async function"),
        source.replace(
            "Promise<IteratorResult<bigint, bigint>>[]",
            "Promise<bigint>",
        ),
    ] {
        assert!(Feature::AsyncQueue.inspect(&bad).is_err());
    }
    Ok(())
}
