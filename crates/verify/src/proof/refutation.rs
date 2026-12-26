//! Reconstruct concrete counterexamples from strictly parsed hints. Lean
//! checks the actual input, the precise verdict and the resulting refutation.
use super::{
    capacity, direct, input_condition,
    samples::{array_samples, display_text, example, number_samples, text_samples, union_samples},
};
use crate::program::{Obligation, Program, Sort};
use crate::Result;
use std::fmt::Write;

fn verdict(key: &str) -> Result<(String, String)> {
    if key == "rejected" {
        return Ok((".rejected".into(), "postcondition false".into()));
    }
    let (location @ ("implementation" | "contract"), fault) =
        key.split_once('.').ok_or("invalid verdict")?
    else {
        return Err("invalid failure location".into());
    };
    let detail = fault_detail(fault)?;
    Ok((
        format!(".{location} .{fault}"),
        format!("{detail} in {location}"),
    ))
}

pub(super) fn fault_detail(fault: &str) -> Result<&'static str> {
    Ok(match fault {
        "bounds" => "index out of bounds",
        "noReturn" => "no matching case",
        "projection" => "narrowed value has the wrong type",
        "divisor" => "division or remainder by zero",
        "exponent" => "negative BigInt exponent",
        "conversion" => "BigInt requires a finite integer",
        "capacity" => "array exceeds the native length limit",
        "textCapacity" => "string exceeds the UTF-16 length limit",
        _ => return Err("invalid failure cause".into()),
    })
}

#[test]
fn verdict_keys_are_closed() {
    assert_eq!(verdict("rejected").unwrap().0, ".rejected");
    assert_eq!(verdict("contract.bounds").unwrap().0, ".contract .bounds");
    for invalid in [
        "accepted",
        "rejected.extra",
        "divisor",
        "implementation.unknown",
        "x.divisor",
        "implementation.divisor\n#check True",
        "contract.bounds.foo",
    ] {
        assert!(verdict(invalid).is_err());
    }
}

pub(super) fn concrete(program: &Program, sort: Sort, x: &str) -> Result<(String, String)> {
    Ok(match sort {
        Sort::Bool => {
            let b = match x {
                "0" => false,
                "1" => true,
                _ => return Err("invalid boolean witness".into()),
            };
            let term = b.to_string();
            (term, b.to_string())
        }
        Sort::Big => {
            let digits = x.strip_prefix('-').unwrap_or(x);
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err("invalid bigint witness".into());
            }
            let term = format!("({x} : Int)");
            (term, format!("{x}n"))
        }
        Sort::Text | Sort::Labels(_) => {
            let index = x.parse::<usize>()?;
            let texts;
            let units = if let Sort::Labels(idx) = sort {
                program.labels[idx].get(index)
            } else {
                texts = text_samples(program);
                texts.get(index)
            }
            .ok_or("invalid string witness")?;
            let term = format!("({units:?} : List UInt16)");
            (term, display_text(units))
        }
        Sort::Number => {
            let samples = number_samples(program);
            let (term, value) = samples
                .get(x.parse::<usize>()?)
                .ok_or("invalid number witness")?;
            let term = term.clone();
            (term, value.clone())
        }
        Sort::Union(mask) => {
            let samples = union_samples(program, mask)?;
            let (term, value) = samples
                .get(x.parse::<usize>()?)
                .ok_or("invalid union witness")?;
            let term = term.clone();
            (term, value.clone())
        }
        Sort::Record(id) => {
            let samples = program.records[id].samples(id);
            let (term, js) = samples
                .get(x.parse::<usize>()?)
                .ok_or("invalid record witness")?;
            let term = term.clone();
            (term, js.clone())
        }
        Sort::Array(item) => {
            let samples = array_samples(program, item);
            let (term, value) = samples
                .get(x.parse::<usize>()?)
                .ok_or("invalid array sample")?;
            let term = format!("({term} : {})", sort.lean());
            (term, value.clone())
        }
    })
}

#[test]
fn witness_keys_cannot_supply_lean_syntax() {
    let program =
        crate::program::translate(include_str!("../../../../proofs/uniqueData.ts")).unwrap();
    for sort in [
        Sort::Big,
        Sort::Bool,
        Sort::Text,
        Sort::Labels(0),
        Sort::Number,
        Sort::Union(3),
        Sort::Record(0),
        Sort::Array(crate::program::Element::Big),
    ] {
        assert!(concrete(&program, sort, "0").is_ok());
        for bad in ["", "-", "--4", "1n", "4a", "1)\n#check True", "x.y", " 0"] {
            assert!(concrete(&program, sort, bad).is_err(), "{sort:?} {bad}");
        }
        if sort != Sort::Big {
            for bad in ["-1", "9999999999999999999"] {
                assert!(concrete(&program, sort, bad).is_err());
            }
        }
    }
}

pub(super) fn emit(
    code: &mut String,
    i: usize,
    program: &Program,
    hint: &str,
    source_level: bool,
) -> Result<String> {
    if let Some(kind) = capacity::Boundary::parse(hint) {
        return capacity::emit(code, program, i, kind, source_level);
    }
    let claim = &program.claims[i].1;
    let parts: Vec<_> = hint.split_whitespace().collect();
    match claim {
        Obligation::Guard(index) => {
            let &[tag, result] = parts.as_slice() else {
                return Err("invalid guard witness".into());
            };
            let value = example(tag)?;
            let result: bool = result.parse()?;
            writeln!(
                code,
                "theorem witness{i} : accepts p{i}.domain .{tag} ∧
    ¬ (eval .{tag} p{i}.body = true ↔ accepts p{i}.target .{tag}) ∧
    eval .{tag} p{i}.body = {result} := by
  have h := refute p{i} .{tag} (by decide)
  exact ⟨h.1, h.2, by decide⟩
theorem source_cause{i} : Source.GuardCounterexample sourceText declarations {index} .{tag} {result} :=
  ⟨p{i}, read_guard{i}, witness{i}⟩
theorem failed{i} : ¬ claim{i} := fun h => source_cause{i}.refutes (bridge{i}.mp h)"
            )?;
            Ok(format!("x = {value}, returns {result}"))
        }
        Obligation::Function {
            implementation,
            contract,
            params,
            ..
        } => {
            if parts.len() != params.len() + 1 {
                return Err("invalid function witness".into());
            }
            let (verdict, reason) = verdict(parts[0])?;
            let mut args = String::new();
            let mut display = Vec::new();
            let mut premises = String::new();
            for (sort, &x) in params.iter().zip(&parts[1..]) {
                if input_condition(program, *sort, "").is_some() {
                    premises.push_str(" (by decide +kernel)");
                }
                let (term, shown) = concrete(program, *sort, x)?;
                write!(args, " {term}")?;
                display.push(shown);
            }
            writeln!(
                code,
                "theorem cause{i} : Term.judge (src{implementation}{args}) (src{contract}{args}) = {verdict} := by decide +kernel
theorem failed{i} : ¬ claim{i} := by
  intro h
  have ok := (Term.accepted_iff (src{implementation}{args}) (src{contract}{args})).mpr ((term_bridge{i}.mp h){args}{premises})
  rw [cause{i}] at ok
  contradiction"
            )?;
            if source_level {
                direct::counterexample(code, i, claim, &args, &verdict)?;
            }
            Ok(format!("({}), {reason}", display.join(", ")))
        }
    }
}
