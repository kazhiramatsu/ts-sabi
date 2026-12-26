//! A proposal contains only observations and individual UTF-16
//! units. The verified search proves minimal length even for a lone
//! surrogate, so no round trip through Rust's Unicode scalar type is used.
use super::{natural, Feature, Proposal, Result};
use crate::proof::samples::display_text;
use std::fmt::Write;

const PROBE: &str = r#"  let f := regexp_file
  match f.findExact with
  | none => IO.println "none"
  | some xs =>
    IO.println (String.intercalate " " ([toString (f.returned xs), toString (f.wanted xs)] ++
      xs.map (fun (u : UInt16) => toString u.toNat)))"#;

#[derive(Debug, PartialEq, Eq)]
struct Witness {
    input: Vec<u16>,
    returned: bool,
    wanted: bool,
}

fn parse(answer: &str) -> Result<Option<Witness>> {
    let mut fields = answer.split_ascii_whitespace();
    let (returned, wanted) = match (fields.next(), fields.next()) {
        (Some("none"), None) => return Ok(None),
        (Some("true"), Some("false")) => (true, false),
        (Some("false"), Some("true")) => (false, true),
        _ => return Err("invalid regexp observation".into()),
    };
    Ok(Some(Witness {
        input: units(fields)?,
        returned,
        wanted,
    }))
}

pub(super) fn units<'a>(fields: impl Iterator<Item = &'a str>) -> Result<Vec<u16>> {
    fields
        .map(|v| {
            if !natural(v) {
                return Err("expected a decimal UTF-16 unit".into());
            }
            Ok(v.parse::<u16>()?)
        })
        .collect()
}

pub(super) fn verify(
    proposal: &Proposal<'_>,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    writeln!(code, "\nopen ECMA.RegExp")?;
    if let Some(Witness {
        input,
        returned,
        wanted,
    }) = parse(&proposal.run(PROBE)?)?
    {
        writeln!(code,"
def regexp_units : JSText.Units := {input:?}

theorem regexp_witness : ShortestFailure sourceText emittedText regexp_file regexp_units :=
  exact_failure (Option.some_get regexp_read).symm (by decide +kernel)

theorem regexp_output :
    regexp_file.returned regexp_units = {returned} ∧ regexp_file.wanted regexp_units = {wanted} := by
  decide +kernel

theorem regexp_program : ¬ ProgramCorrect sourceText emittedText := regexp_witness.refutes")?;
        audits.extend(["regexp_witness".into(), "regexp_output".into()]);
        return Ok((format!("{name}: counterexample ({}), returned {returned}, expected {wanted}, postcondition false",display_text(&input)),1));
    }
    writeln!(
        code,
        "
theorem regexp_program : ProgramCorrect sourceText emittedText :=
  proved_all (Option.some_get regexp_read).symm (by decide +kernel)"
    )?;
    Ok((format!("{name}: {}", Feature::RegExp.note()), 0))
}

pub(super) fn index(
    source: &str,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    writeln!(
        code,
        "
open ECMA.RegExp.Index

theorem regexp_index_execution (xs : JSText.Units) (start : JSNumber) :
    (readTS sourceText).map (fun source => source.execute xs start) =
    (readJS emittedText).map (fun target => target.execute xs start) :=
  regexp_index_pair.execution xs start

open ECMA.Objects in
theorem regexp_index_heap (xs : JSText.Units) (start : JSNumber)
    (s : Heap) (x : Ref) (hooks : Hooks)
    (initial : (s x).own ECMA.RegExp.Index.indexKey =
      some (ECMA.RegExp.Index.Cell.descriptor ⟨start,true⟩)) :
    ∃ final b events,
      regexp_index_file.matcher.invokeMany hooks x xs regexp_index_file.moreCalls s =
        some ⟨final, .ok b, events⟩ ∧
      (regexp_index_file.execute xs start).result = .ok b ∧
      events.length = regexp_index_file.moreCalls + 1 ∧
      ordinaryGet hooks 1 x ECMA.RegExp.Index.indexKey (.ref x) final =
        some ⟨final,.ok (.prim (.num (regexp_index_file.returned xs start))),[]⟩ ∧
      (∀ y, y ≠ x → final y = s y) ∧
      (∀ k, k ≠ ECMA.RegExp.Index.indexKey → (final x).own k = (s x).own k) :=
  regexp_index_pair.heap xs start s x hooks initial"
    )?;
    audits.extend(["regexp_index_execution".into(), "regexp_index_heap".into()]);
    if super::inspect::strict_index_bound(source)? {
        writeln!(
            code,
            "
theorem regexp_index_witness :
    ShortestFailure sourceText emittedText regexp_index_file [] (.ord 0) :=
  exact_failure (Option.some_get regexp_index_read).symm (by decide +kernel)

theorem regexp_index_output : regexp_index_file.returned [] (.ord 0) = .ord 0 :=
  regexp_index_witness.returned

theorem regexp_index_program : ¬ ProgramCorrect sourceText emittedText :=
  regexp_index_witness.refutes"
        )?;
        audits.extend(["regexp_index_witness".into(), "regexp_index_output".into()]);
        return Ok((
            format!("{name}: counterexample (\"\", 0), returned 0, postcondition false"),
            1,
        ));
    }
    writeln!(
        code,
        "
theorem regexp_index_program : ProgramCorrect sourceText emittedText :=
  proved_all (Option.some_get regexp_index_read).symm (by decide +kernel)

open ECMA.Objects in
theorem regexp_index_heap_post (xs : JSText.Units) (legal : JSText.Valid xs)
    (start : JSNumber) (num : start.Valid) (s : Heap) (x : Ref) (hooks : Hooks)
    (initial : (s x).own ECMA.RegExp.Index.indexKey =
      some (ECMA.RegExp.Index.Cell.descriptor ⟨start,true⟩)) :
    ∃ final b events out,
      regexp_index_file.matcher.invokeMany hooks x xs regexp_index_file.moreCalls s =
        some ⟨final,.ok b,events⟩ ∧
      ordinaryGet hooks 1 x ECMA.RegExp.Index.indexKey (.ref x) final =
        some ⟨final,.ok (.prim (.num out)),[]⟩ ∧
      regexp_index_file.post xs out = true ∧ events.length = regexp_index_file.moreCalls + 1 ∧
      (∀ y, y ≠ x → final y = s y) ∧
      (∀ k, k ≠ ECMA.RegExp.Index.indexKey → (final x).own k = (s x).own k) :=
  regexp_index_pair.heap_post regexp_index_program xs legal start num s x hooks initial"
    )?;
    audits.push("regexp_index_heap_post".into());
    Ok((format!("{name}: {}", Feature::RegExpIndex.note()), 0))
}

#[test]
fn only_utf16_units_and_opposite_results_enter_the_certificate() -> Result<()> {
    assert_eq!(parse("true false")?.unwrap().input, Vec::<u16>::new());
    assert_eq!(parse("false true 55357")?.unwrap().input, [0xd83d]);
    assert_eq!(parse("true false 0 65535")?.unwrap().input, [0, u16::MAX]);
    assert_eq!(parse("none")?, None);
    for s in [
        "",
        "none 0",
        "true true",
        "false false 1",
        "true",
        "true false -1",
        "true false +1",
        "false true 01",
        "true false 65536",
        "false true 97]",
        "true false 99\n#eval",
    ] {
        assert!(parse(s).is_err(), "{s}");
    }
    Ok(())
}

const POSITION_PROBE: &str = r#"  let f := regexp_position_file
  match f.findExact with
  | none => IO.println "none"
  | some xs =>
    let comparison := ((f.other xs).map toString).getD (toString f.atStart)
    IO.println (String.intercalate " " ([toString (f.returned xs), comparison, toString (f.wanted xs)] ++
      xs.map (fun (u : UInt16) => toString u.toNat)))"#;

#[derive(Debug, PartialEq, Eq)]
struct Position {
    input: Vec<u16>,
    returned: i64,
    other: Option<i64>,
    at_start: bool,
    wanted: bool,
}

fn parse_position(answer: &str) -> Result<Option<Position>> {
    if answer.trim() == "none" {
        return Ok(None);
    }
    let mut fields = answer.split_ascii_whitespace();
    let offset = |s: &str| -> Result<i64> {
        if s != "-1" && !natural(s) {
            return Err("invalid first match offset".into());
        }
        Ok(s.parse::<i64>()?)
    };
    let returned = offset(fields.next().ok_or("missing first match offset")?)?;
    let (at_start, other) = match fields.next().ok_or("missing position condition")? {
        "true" => (true, None),
        "false" => (false, None),
        n => (false, Some(offset(n)?)),
    };
    let wanted = fields
        .next()
        .ok_or("missing position postcondition")?
        .parse::<bool>()?;
    let input = units(fields)?;
    let actual = if let Some(target) = other {
        returned == target
    } else if at_start {
        returned == 0
    } else {
        returned >= 0
    };
    if returned.max(other.unwrap_or(-1)) > input.len() as i64 || actual == wanted {
        return Err("invalid position witness".into());
    }
    Ok(Some(Position {
        input,
        returned,
        other,
        at_start,
        wanted,
    }))
}

pub(super) fn position(
    proposal: &Proposal<'_>,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    writeln!(
        code,
        "
open ECMA.RegExp.Position

theorem regexp_position_execution (xs : JSText.Units) :
    (readTS sourceText).map (fun source => source.number xs) =
    (readJS emittedText).map (fun target => target.number xs) :=
  regexp_position_pair.execution xs

theorem regexp_position_earliest (xs : JSText.Units) (legal : JSText.Valid xs) :
    regexp_position_file.literal.Returns xs (regexp_position_file.returned xs) ∧
    (regexp_position_file.number xs).toBig? = some (regexp_position_file.returned xs) :=
  ⟨regexp_position_file.earliest xs,regexp_position_file.converted xs legal⟩"
    )?;
    audits.extend([
        "regexp_position_execution".into(),
        "regexp_position_earliest".into(),
    ]);
    if let Some(Position {
        input,
        returned,
        other,
        at_start,
        wanted,
    }) = parse_position(&proposal.run(POSITION_PROBE)?)?
    {
        let rhs = other.map_or_else(|| "none".into(), |n| format!("some ({n})"));
        writeln!(code,"
def regexp_units : JSText.Units := {input:?}

theorem regexp_position_witness : ShortestFailure sourceText emittedText regexp_position_file regexp_units :=
  exact_failure (Option.some_get regexp_position_read).symm (by decide +kernel)

theorem regexp_position_output :
    regexp_position_file.returned regexp_units = ({returned}) ∧
    regexp_position_file.other regexp_units = {rhs} ∧
    regexp_position_file.atStart = {at_start} ∧
    regexp_position_file.wanted regexp_units = {wanted} := by
  decide +kernel

theorem regexp_position_program : ¬ ProgramCorrect sourceText emittedText :=
  regexp_position_witness.refutes")?;
        audits.extend([
            "regexp_position_witness".into(),
            "regexp_position_output".into(),
        ]);
        let expected = match (other, at_start, wanted) {
            (Some(n), _, true) => format!("position {n}"),
            (Some(n), _, false) => format!("a result other than {n}"),
            (None, true, true) => "position 0".into(),
            (None, true, false) => "a result other than 0".into(),
            (None, false, true) => "a match".into(),
            (None, false, false) => "no match".into(),
        };
        return Ok((format!("{name}: counterexample ({}), returned {returned}, expected {expected}, postcondition false",display_text(&input)),1));
    }
    writeln!(
        code,
        "
theorem regexp_position_program : ProgramCorrect sourceText emittedText :=
  proved_all (Option.some_get regexp_position_read).symm (by decide +kernel)"
    )?;
    Ok((format!("{name}: {}", Feature::RegExpPosition.note()), 0))
}

#[test]
fn position_witnesses_validate_the_offset_and_the_observation() -> Result<()> {
    assert_eq!(parse_position("none")?, None);
    assert_eq!(parse_position("-1 0 true")?.unwrap().other, Some(0));
    assert_eq!(parse_position("1 1 false 97")?.unwrap().other, Some(1));
    assert_eq!(parse_position("-1 false true")?.unwrap().returned, -1);
    assert_eq!(
        parse_position("1 true true 55296")?.unwrap().input,
        [0xd800]
    );
    for bad in [
        "",
        "none 0",
        "0 00 true",
        "-1 -1 true",
        "-1 1 true",
        "1 -2 true 97",
        "00 false false",
        "-0 false false",
        "-2 true true",
        "+1 true true 9",
        "0 true true",
        "-1 false false",
        "1 false false",
        "0 true false 65536",
        "1 true true 9\n#check",
    ] {
        assert!(parse_position(bad).is_err(), "{bad}");
    }
    Ok(())
}
