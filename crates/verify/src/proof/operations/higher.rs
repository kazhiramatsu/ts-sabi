//! Dense array contracts. Positive decisions cover the whole input domain.
//! Splice length failures use arithmetic even at the native array limit.
use super::{integer, literals, natural, Feature, Proposal, Result};
use std::fmt::Write;

struct Witness {
    captured: bool,
    elements: String,
    value: String,
    result: String,
    display: String,
}

fn parse(feature: Feature, answer: &str) -> Result<Option<Witness>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [arity, c, result, xs @ ..] = fields.as_slice() else {
        return Err("missing array callback witness".into());
    };
    let captured = match *arity {
        "array" if *c == "0" => false,
        // The decision procedures use a two-dimensional grid. The first
        // coordinate remains in the proof even when the source has no capture.
        "point"
            if matches!(
                feature,
                Feature::ArraySearch
                    | Feature::ArrayMethods
                    | Feature::AsyncArrayFold
                    | Feature::AsyncArrayFind
            ) && integer(c) =>
        {
            false
        }
        "capture" if integer(c) => true,
        _ => return Err("invalid capture".into()),
    };
    if xs.len() > 3 || !xs.iter().all(|x| integer(x)) {
        return Err("invalid array callback input".into());
    }
    let (result, output) = match (feature, *result) {
        (Feature::ArraySearch, b @ ("true" | "false")) => (b.to_owned(), b.to_owned()),
        (Feature::ArrayMethods | Feature::AsyncArrayFold | Feature::AsyncArrayFind, n)
            if integer(n) =>
        {
            (n.to_owned(), format!("{n}n"))
        }
        (
            Feature::ArrayIndexed | Feature::ArraySort | Feature::ArrayStack | Feature::ArraySplice,
            s,
        ) => {
            let list = s.strip_prefix("list:").ok_or("expected array output")?;
            let ys = if list.is_empty() {
                Vec::new()
            } else {
                list.split(',').collect()
            };
            let valid_length = match feature {
                Feature::ArrayStack => xs.len() <= 1 && ys.len() == 1,
                // Splice insertion values can be observed on the empty input.
                Feature::ArraySplice => xs.is_empty(),
                _ => ys.len() == xs.len(),
            };
            if !valid_length || !ys.iter().all(|y| integer(y)) {
                return Err("invalid indexed output".into());
            }
            (format!("[{}]", ys.join(", ")), render(&ys))
        }
        _ => return Err("invalid array callback result".into()),
    };
    let values = render(xs);
    let argument = if captured {
        format!(", {c}n")
    } else {
        String::new()
    };
    Ok(Some(Witness {
        captured,
        elements: format!("[{}]", xs.join(", ")),
        value: (*c).to_owned(),
        result,
        display: format!("({values}{argument}), returned {output}, postcondition false"),
    }))
}

pub(super) fn render(xs: &[&str]) -> String {
    let values = xs
        .iter()
        .map(|n| format!("{n}n"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("[{values}]")
}

const SPLICE_PROBE: &str = r#"  let f := array_splice_file
  match f.findExact with
  | none => IO.println "none"
  | some (.length n) =>
    IO.println (String.intercalate " " ["length", toString n,
      toString (f.edit.lengthAt n), toString (f.spec.lengthAt n)])
  | some (.items c) =>
    let kind := if f.capture.isSome then "capture" else "array"
    IO.println (String.intercalate " " [kind, toString c,
      "list:" ++ String.intercalate "," ((f.edit.values c).map toString)])"#;

fn length_refutation(answer: &str, code: &mut String, audits: &mut Vec<String>) -> Result<String> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    let ["length", n, actual, expected] = fields.as_slice() else {
        return Err("missing splice lengths".into());
    };
    if actual == expected
        || !fields[1..]
            .iter()
            .all(|v| natural(v) && v.parse::<u32>().is_ok())
    {
        return Err("invalid splice lengths".into());
    }
    writeln!(code,"
theorem array_splice_witness :
    array_splice_file.findExact = some (.length {n}) := by decide +kernel

theorem array_splice_minimum :
    LengthFailure sourceText emittedText array_splice_file {n} {actual} {expected} ∧
    ∀ xs : List Int, xs.length < {n} → ∀ c, check sourceText emittedText xs c = some true := by
  have result := exact_length (f := array_splice_file) (Option.some_get array_splice_read).symm (by rfl') array_splice_witness
  have actual : array_splice_file.edit.lengthAt {n} = {actual} := by decide +kernel
  have expected : array_splice_file.spec.lengthAt {n} = {expected} := by decide +kernel
  rw [actual, expected] at result
  exact result

theorem array_splice_output : LengthFailure sourceText emittedText array_splice_file {n} {actual} {expected} :=
  array_splice_minimum.1

theorem array_splice_program : ¬ ProgramCorrect sourceText emittedText :=
  array_splice_output.refutes")?;
    audits.extend([
        "array_splice_witness".into(),
        "array_splice_minimum".into(),
        "array_splice_output".into(),
    ]);
    Ok(format!("any input array of length {n}, returned length {actual}, expected length {expected}, postcondition false"))
}

const STACK_PROBE: &str = r#"  let f := array_stack_file
  match f.findExact with
  | none => IO.println "none"
  | some (xs, c) =>
    let kind := if f.capture.isSome then "capture" else "array"
    IO.println (String.intercalate " " ([kind, toString c,
      "list:" ++ toString (f.newLast xs c)] ++ xs.map toString))"#;

const SORT: &str = "  · intro c x y h
    simp [Source.letters, Numeral.digit, Option.guard, File.rank, File.expected,
      Key.rank, Key.value, ECMA.Arrays.Indexed.Formula.value] at h ⊢
    first | exact h | omega | grind";

// For arithmetic pipelines with supported index guards, use the certified
// search. Materialize a small answer only for presentation. The proof never
// constructs the array at a large index.
const INDEXED_PROBE: &str = r#"  if f.supported then
    match f.search with
    | none => IO.println "exact"
    | some (c,i,x) =>
      let kind := if f.capture.isSome then "capture" else "array"
      let ys := if i < 8 then (List.range (i+1)).map fun j => f.test c j x else []
      IO.println (String.intercalate " " (["indexed", kind, toString c, toString i, toString x,
        toString (f.test c i x), toString (f.expected c i x)] ++ ys.map toString))
    return"#;

fn indexed_result(
    answer: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    if answer.trim() == "exact" {
        writeln!(
            code,
            "
theorem array_indexed_program : ProgramCorrect sourceText emittedText := by
  apply ECMA.Arrays.Indexed.proved_supported
  · rfl'
  · decide +kernel"
        )?;
        return Ok((format!("{name}: {}", Feature::ArrayIndexed.note()), 0));
    }
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    let ["indexed", arity, c, i, x, actual, expected, ys @ ..] = fields.as_slice() else {
        return Err("invalid map witness".into());
    };
    let captured = match *arity {
        "array" if *c == "0" => false,
        "capture" if integer(c) => true,
        _ => return Err("invalid map capture".into()),
    };
    if !natural(i) || ![x, actual, expected].into_iter().all(|v| integer(v)) || actual == expected {
        return Err("invalid map observation".into());
    }
    let length = i
        .parse::<u32>()?
        .checked_add(1)
        .ok_or("map index outside native length")?;
    if (length <= 8
        && (ys.len() != length as usize
            || ys.last() != Some(actual)
            || !ys.iter().all(|y| integer(y))))
        || (length > 8 && !ys.is_empty())
    {
        return Err("inconsistent finite map observation".into());
    }
    writeln!(
        code,
        "
theorem array_indexed_arity : array_indexed_file.capture.isSome = {captured} := by rfl'

theorem array_indexed_witness :
    ShortestFailure sourceText emittedText array_indexed_file ({c}) {i} ({x}) :=
  search_failure (Option.some_get array_indexed_read).symm (by rfl') (by decide +kernel)

theorem array_indexed_output :
    array_indexed_file.test ({c}) {i} ({x}) = {actual} ∧
    array_indexed_file.expected ({c}) {i} ({x}) = {expected} :=
  ⟨by rfl', by rfl'⟩

theorem array_indexed_program : ¬ ProgramCorrect sourceText emittedText :=
  array_indexed_witness.refutes"
    )?;
    audits.extend(["arity", "witness", "output"].map(|s| format!("array_indexed_{s}")));
    let display = if ys.is_empty() {
        let arg = if captured {
            format!(", capture {c}n")
        } else {
            String::new()
        };
        format!("array of length {length} filled with {x}n{arg}, index {i} returned {actual}n, expected {expected}n")
    } else {
        let arg = if captured {
            format!(", {c}n")
        } else {
            String::new()
        };
        let outputs = ys.join(", ");
        writeln!(
            code,
            "
theorem array_indexed_values :
    array_indexed_file.output (witnessInput {i} ({x})) ({c}) = some [{outputs}] := by rfl'"
        )?;
        audits.push("array_indexed_values".into());
        format!(
            "({}{arg}), returned {}",
            render(&vec![*x; length as usize]),
            render(ys)
        )
    };
    Ok((
        format!("{name}: counterexample {display}, postcondition false"),
        1,
    ))
}

const INDEXED: &str = "  · intro c i x
    simp [Source.letters, Numeral.digit, Option.guard, File.test, File.expected,
      applyStages, Formula.value, ECMA.AsyncFunctions.Comparison.eval] <;> first | omega | grind";

const FOLD: &str = "  · intro c
    first
      | rfl'
      | simp [ECMA.Arrays.Methods.File.initial, ECMA.Arrays.Methods.File.expectedInitial, ECMA.Arrays.Methods.close, Source.letters, Numeral.digit,
          ECMA.Effect.put, ECMA.AsyncFunctions.Arithmetic.eval] <;> grind
  · intro c a x
    simp [Source.letters, Numeral.digit, ECMA.Arrays.Methods.File.step,
      ECMA.Arrays.Methods.File.expectedStep, ECMA.Arrays.Methods.Fold.step, ECMA.Arrays.Methods.emit, ECMA.Arrays.Methods.Stage.emit, ECMA.Arrays.Methods.close,
      ECMA.Arrays.Methods.Expression.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.Effect.put, Option.guard] <;> grind";

// The candidate bound counts pairs before deduplication. Keep expensive
// residue tables out of the kernel and retain the independent arithmetic
// proof for cases outside this decision procedure.
const CALLBACK_PROBE: &str = r#"  if f.supported && f.estimate ≤ 8192 then
    match f.findExact with
    | none => IO.println "exact none"
    | some (arr,c) =>
      let some y := f.output arr c | IO.println "unsupported"; return
      let kind := if f.capture.isSome then "capture" else "point"
      IO.println (String.intercalate " " (["exact",kind,toString c,toString y] ++ arr.map toString))
    return"#;

const ASYNC_FIND: &str = "  · intro c
    first
      | rfl'
      | simp [File.initial, Query.seed, ECMA.Arrays.Methods.close, Source.letters, Numeral.digit,
          ECMA.Effect.put, ECMA.AsyncFunctions.Arithmetic.eval] <;> grind
  · intro c x
    simp [Source.letters, Numeral.digit, File.test, Query.test, ECMA.Arrays.Methods.close,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, Option.guard] <;> grind";

const QUERY: &str = "  · rfl'
  · intro c x
    simp [Source.letters, Numeral.digit, File.test,
      File.expected, Query.matches, Method.stop, Query.apply, ECMA.Arrays.Methods.close,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, Option.guard] <;> grind";

pub(super) fn verify(
    feature: Feature,
    proposal: &Proposal<'_>,
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    // For sort, the characterization theorem reduces all arrays to
    // ordered pairs. Try a direction change and a sign tie first.
    let arrays = match feature {
        Feature::ArraySort => "([[0,1],[1,-1]] ++ _pairs).eraseDups",
        Feature::ArraySearch => "[[]] ++ (xs.map fun x => [x])",
        _ => "[[]] ++ (xs.map fun x => [x]) ++ _pairs",
    };
    let (proof, encode, bound, legal) = match feature {
        Feature::ArrayMethods | Feature::AsyncArrayFold => (FOLD, "toString y", "", ""),
        Feature::AsyncArrayFind => (ASYNC_FIND, "toString y", "", ""),
        Feature::ArraySearch => (QUERY, "toString y", "", ""),
        Feature::ArraySort | Feature::ArrayIndexed | Feature::ArrayStack | Feature::ArraySplice => {
            (
                match feature {
                    Feature::ArraySort => SORT,
                    Feature::ArrayStack | Feature::ArraySplice => "  · decide +kernel",
                    _ => INDEXED,
                },
                r#""list:" ++ String.intercalate "," (y.map toString)"#,
                " (legal : xs.length < NativeArray.limit)",
                " legal",
            )
        }
        _ => return Err("unexpected callback method".into()),
    };
    let ns = feature.scope();
    let prefix = feature.label();
    let exhaustive = matches!(feature, Feature::ArraySplice | Feature::ArrayStack);
    let answer = if feature == Feature::ArrayStack {
        proposal.run(STACK_PROBE)?
    } else if feature == Feature::ArraySplice {
        proposal.run(SPLICE_PROBE)?
    } else {
        let inputs = literals(source).join(", ");
        let decision = match feature {
            Feature::ArrayIndexed => INDEXED_PROBE,
            Feature::ArraySearch
            | Feature::ArrayMethods
            | Feature::AsyncArrayFold
            | Feature::AsyncArrayFind => CALLBACK_PROBE,
            _ => "",
        };
        proposal.run(&format!(
            r#"  let f := {prefix}_file
{decision}
  let seeds : List Int := [{inputs}]
  let xs := (seeds.flatMap fun n => [n,-n,n+1,-n-1]).eraseDups
  let base := xs.take 8
  let _pairs := base.flatMap fun x => base.map fun y => [x,y]
  let arrays : List (List Int) := {arrays}
  let values := if f.capture.isSome then xs else [0]
  for arr in arrays do
    for c in values do
      unless f.judge arr c do
        let some y := f.output arr c | IO.println "unsupported"; return
        let kind := if f.capture.isSome then "capture" else "array"
        IO.println (String.intercalate " " ([kind,toString c,{encode}] ++ arr.map toString))
        return
  IO.println "none""#
        ))?
    };
    // Evaluating the concrete Number index in the witness needs the
    // binary64 conversion scale, 2^1074.
    if matches!(
        feature,
        Feature::ArrayIndexed | Feature::ArraySort | Feature::ArrayStack | Feature::ArraySplice
    ) && answer.trim() != "none"
    {
        writeln!(code, "set_option exponentiation.threshold 4096")?;
    }
    writeln!(
        code,
        "
open {ns}

theorem {prefix}_execution (xs : List Int){bound} (c : Int) :
    (readTS sourceText).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS emittedText).map (fun target => target.output xs c) :=
  {prefix}_pair.execution xs{legal} c"
    )?;
    audits.push(format!("{prefix}_execution"));
    if feature == Feature::ArrayIndexed
        && (answer.trim() == "exact" || answer.starts_with("indexed "))
    {
        return indexed_result(&answer, name, code, audits);
    }
    if feature == Feature::ArraySplice && answer.starts_with("length ") {
        let display = length_refutation(&answer, code, audits)?;
        return Ok((format!("{name}: counterexample {display}"), 1));
    }
    let exact_query = matches!(
        feature,
        Feature::ArraySearch
            | Feature::ArrayMethods
            | Feature::AsyncArrayFold
            | Feature::AsyncArrayFind
    ) && answer.starts_with("exact ");
    let response = if exact_query {
        answer
            .strip_prefix("exact ")
            .ok_or("invalid exact response")?
    } else {
        &answer
    };
    if let Some(Witness {
        captured,
        elements,
        value,
        result,
        display,
    }) = parse(feature, response)?
    {
        writeln!(
            code,
            "
theorem {prefix}_arity : {prefix}_file.capture.isSome = {captured} := by rfl'

theorem {prefix}_output : {prefix}_file.output {elements} ({value}) = some ({result}) := by rfl'

theorem {prefix}_witness : check sourceText emittedText {elements} ({value}) = some false := by rfl'

theorem {prefix}_program : ¬ ProgramCorrect sourceText emittedText :=
  {ns}.failed_at {elements} ({value}) {prefix}_witness"
        )?;
        if feature == Feature::ArraySplice {
            writeln!(
                code,
                "
theorem array_splice_items : ItemsFailure sourceText emittedText array_splice_file ({value}) :=
  exact_items (Option.some_get array_splice_read).symm (by rfl') (by decide +kernel)"
            )?;
            audits.push("array_splice_items".into());
        } else if exact_query {
            let supported = if matches!(
                feature,
                Feature::ArrayMethods | Feature::AsyncArrayFold | Feature::AsyncArrayFind
            ) {
                " (by rfl')"
            } else {
                ""
            };
            writeln!(code, "
theorem {prefix}_minimum : ShortestFailure sourceText emittedText {prefix}_file {elements} ({value}) :=
  exact_failure (Option.some_get {prefix}_read).symm{supported} (by decide +kernel)")?;
            audits.push(format!("{prefix}_minimum"));
        } else if feature == Feature::ArrayStack {
            writeln!(code,"
theorem array_stack_minimum : ShortestFailure sourceText emittedText array_stack_file {elements} ({value}) :=
  exact_failure (Option.some_get array_stack_read).symm (by rfl') (by decide +kernel)")?;
            audits.push("array_stack_minimum".into());
        }
        audits.extend(["arity", "output", "witness"].map(|suffix| format!("{prefix}_{suffix}")));
        return Ok((format!("{name}: counterexample {display}"), 1));
    }
    let method = if exhaustive || exact_query {
        "proved_all"
    } else {
        "verify"
    };
    let proof = if exact_query {
        "  · decide +kernel"
    } else {
        proof
    };
    writeln!(
        code,
        "
set_option linter.unusedSimpArgs false in
theorem {prefix}_program : ProgramCorrect sourceText emittedText := by
  apply {ns}.{method}
  · rfl'
{proof}"
    )?;
    Ok((format!("{name}: {}", feature.note()), 0))
}

#[test]
fn indexed_replay_uses_the_final_bad_position_and_limits_expansion() -> Result<()> {
    let mut code = String::new();
    let mut audits = vec![];
    for bad in [
        "indexed array 1 1 0 0 1 0 0",
        "indexed array 0 1 0 0 1 0 1",
        "indexed array 0 4294967295 1 2 1",
        "indexed capture 1 1 0 0 1",
        "indexed capture 1 0 0 1 1 1",
        "indexed capture 1 9 0 1 0 1",
        "indexed capture 1 0 0 1 0 1]",
    ] {
        assert!(indexed_result(bad, "map", &mut code, &mut audits).is_err());
    }
    assert!(code.is_empty());
    let (display, bad) = indexed_result(
        "indexed capture 1 4294967294 0 1 0",
        "map",
        &mut code,
        &mut audits,
    )?;
    assert!(display.contains("4294967295"));
    assert_eq!(bad, 1);
    assert!(!code.contains("witnessInput"));
    Ok(())
}

#[test]
fn splice_witness_supports_full_native_lengths() -> Result<()> {
    let mut code = String::new();
    let mut audits = vec![];
    for bad in [
        "length 1 2 2",
        "length 4294967296 0 2",
        "length 0 0 -1",
        "length 0 2 1]",
        "length 1 0",
    ] {
        assert!(length_refutation(bad, &mut code, &mut audits).is_err());
    }
    assert!(code.is_empty() && audits.is_empty());
    length_refutation(
        "length 4294967295 4294967294 4294967295",
        &mut code,
        &mut audits,
    )?;
    assert_eq!(audits.len(), 3);
    assert!(code.contains("array_splice_minimum.1"));
    assert!(parse(Feature::ArraySplice, "capture 0 list:-1,0")?.is_some());
    assert!(parse(Feature::ArraySplice, "array 0 list:2 1").is_err());
    Ok(())
}

#[test]
fn callback_observations_must_use_the_correct_types() -> Result<()> {
    let seed = parse(Feature::ArrayMethods, "array 0 1")?.unwrap();
    assert_eq!(seed.display, "([]), returned 1n, postcondition false");
    let p = parse(Feature::ArraySearch, "point 17 false 4")?.unwrap();
    assert!(!p.captured);
    assert_eq!(p.value, "17");
    assert_eq!(p.display, "([4n]), returned false, postcondition false");
    assert!(parse(Feature::ArraySort, "point 1 list:13 13").is_err());
    let w = parse(Feature::ArraySearch, "capture -2 false 4")?.unwrap();
    assert_eq!(
        w.display,
        "([4n], -2n), returned false, postcondition false"
    );
    for s in [
        "array 2 1",
        "capture 1 false",
        "array 0 +1",
        "array 0 1 1 2 3 4",
        "capture -0 3 0",
    ] {
        assert!(parse(Feature::ArrayMethods, s).is_err(), "{s}");
    }
    assert!(parse(Feature::ArraySearch, "capture 0 1 3").is_err());
    assert!(parse(Feature::ArrayStack, "capture 2 list:2")?.is_some());
    assert!(parse(Feature::ArrayStack, "array 0 list:").is_err());
    assert!(parse(Feature::ArrayStack, "array 0 list:2,3 1").is_err());
    let indexed = parse(Feature::ArrayIndexed, "capture -1 list:-1,0 0 0")?.unwrap();
    assert_eq!(indexed.result, "[-1, 0]");
    assert!(parse(Feature::ArrayIndexed, "array 0 list:2 0 0").is_err());
    assert!(parse(Feature::ArrayIndexed, "array 0 list:2] 0").is_err());
    Ok(())
}
