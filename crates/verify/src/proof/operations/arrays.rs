//! Exact dense-array counterexamples. A typed bounds check may fail even
//! though the JavaScript observation of that read is simply undefined.
use super::{integer, Feature, Proposal, Result};
use std::fmt::Write;

#[derive(Debug)]
struct Witness {
    lean: String,
    reason: &'static str,
    arguments: String,
    result: String,
    keyed: bool,
}

fn parse(answer: &str) -> Result<Option<Witness>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    let [kind, index, cause, returned, values @ ..] = fields.as_slice() else {
        return match fields.as_slice() {
            ["none"] => Ok(None),
            _ => Err("invalid array witness".into()),
        };
    };
    let keyed = match *kind {
        "key" => true,
        "array" => false,
        _ => return Err("invalid array arity".into()),
    };
    if !integer(index) || !values.iter().all(|n| integer(n)) {
        return Err("invalid array key or values".into());
    }
    let reason = match *cause {
        "implementation" => "out of bounds in implementation",
        "specification" => "out of bounds in contract",
        "mismatch" => "postcondition false",
        _ => return Err("invalid array failure".into()),
    };
    let (value, result) = match *returned {
        "absent" => (".undef".to_owned(), "undefined".to_owned()),
        "length" => (
            format!(".num (.fromBig {})", values.len()),
            values.len().to_string(),
        ),
        n if integer(n) => (format!(".big ({n})"), format!("{n}n")),
        _ => return Err("invalid array result".into()),
    };
    let items = values
        .iter()
        .map(|v| format!("{v}n"))
        .collect::<Vec<_>>()
        .join(", ");
    let arguments = if keyed {
        format!("[{items}], {index}")
    } else {
        format!("[{items}]")
    };
    let lean = format!("⟨[{}], {index}, {value}, .{cause}⟩", values.join(", "));
    Ok(Some(Witness {
        lean,
        reason,
        arguments,
        result,
        keyed,
    }))
}

pub(super) fn verify(
    proposal: &Proposal<'_>,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let answer = proposal.run(r#"  match array_read_file.witness with
  | none => IO.println "none"
  | some w =>
    let kind := if array_read_file.index.isSome then "key" else "array"
    let reason := match w.reason with
      | .implementation => "implementation"
      | .specification => "specification"
      | .mismatch => "mismatch"
    let result := match w.returned with
      | .big x => toString x
      | .undef => "absent"
      | .num _ => "length"
      | _ => "unsupported"
    IO.println (String.intercalate " " ([kind, toString w.index, reason, result] ++ w.values.map toString))"#)?;
    // Binary64 evaluation uses the same scale as the scalar certificates.
    writeln!(
        code,
        "\nset_option exponentiation.threshold 4096\nopen ECMA.Arrays"
    )?;
    if let Some(Witness {
        lean,
        reason,
        arguments,
        result,
        keyed,
    }) = parse(&answer)?
    {
        writeln!(
            code,
            "
def array_observation : Witness := {lean}

theorem array_read_arity : array_read_file.index.isSome = {keyed} := by rfl'

theorem array_read_witness : array_read_file.witness = some array_observation := by rfl'

theorem array_read_output : array_read_file.Counterexample array_observation :=
  ECMA.Arrays.File.witness_sound array_read_witness

theorem array_read_program : ¬ ProgramCorrect sourceText emittedText :=
  ECMA.Arrays.failed_at (Option.some_get array_read_read).symm array_read_witness"
        )?;
        audits.extend([
            "array_read_arity".into(),
            "array_read_witness".into(),
            "array_read_output".into(),
        ]);
        return Ok((
            format!("{name}: counterexample ({arguments}), returned {result}, {reason}"),
            1,
        ));
    }
    writeln!(
        code,
        "
theorem array_read_program : ProgramCorrect sourceText emittedText :=
  ECMA.Arrays.verify (Option.some_get array_read_read).symm (by rfl')"
    )?;
    Ok((format!("{name}: {}", Feature::ArrayRead.note()), 0))
}

#[test]
fn validates_dense_witness_and_distinguishes_the_typed_and_dynamic_observations() -> Result<()> {
    let w = parse("key -2 mismatch 1 0 1 2")?.unwrap();
    assert_eq!(w.arguments, "[0n, 1n, 2n], -2");
    assert_eq!(w.lean, "⟨[0, 1, 2], -2, .big (1), .mismatch⟩");
    let b = parse("array 0 implementation absent\n")?.unwrap();
    assert_eq!(b.arguments, "[]");
    assert_eq!(b.result, "undefined");
    assert_eq!(b.reason, "out of bounds in implementation");
    assert!(parse("none")?.is_none());
    for s in [
        "",
        "none 3",
        "key -0 mismatch 0",
        "array 0 misuse 3",
        "arg 0 mismatch absent",
        "key 0 mismatch +1",
        "array 0 mismatch length 00",
        "array 1 mismatch 0]",
    ] {
        assert!(parse(s).is_err(), "{s}");
    }
    Ok(())
}
