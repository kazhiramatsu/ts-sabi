//! The search is an untrusted aid. It never discharges a proof obligation.
use super::{
    capacity, diagnostics, direct,
    samples::{array_samples, number_samples, text_samples, union_samples},
    Model,
};
use crate::program::{Obligation, Program, Sort};
use crate::{Mode, Result};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::path::Path;

pub(super) struct Suggestions {
    pub hints: Vec<String>,
    pub ambiguous: BTreeMap<usize, String>,
    pub partial: BTreeMap<usize, String>,
    pub plans: BTreeMap<usize, direct::Plan>,
}

// Use the same encoding for argument values and proposed results. Each
// key is checked against the corresponding table during reconstruction.
pub(super) fn domain(
    code: &mut String,
    program: &Program,
    sort: Sort,
    name: &str,
    key: &str,
    small: bool,
) -> Result<(String, String)> {
    let indices = |n: usize| format!("((List.range {n}).map Int.ofNat)");
    Ok(match sort {
        Sort::Big => {
            let keys = if small {
                "[0,1,-1,2,-2,3,4,5]"
            } else {
                "probes"
            };
            (keys.into(), format!("({key})"))
        }
        Sort::Bool => ("[0, 1]".into(), format!("({key} != 0)")),
        Sort::Text => ("sampleKeys".into(), format!("(samples[{key}.toNat]!)")),
        Sort::Labels(idx) => {
            let labels = &program.labels[idx];
            (
                indices(labels.len()),
                format!("(({labels:?} : List (List UInt16))[{key}.toNat]!)"),
            )
        }
        Sort::Number => (
            "numberKeys".into(),
            format!("(numberSamples[{key}.toNat]!)"),
        ),
        Sort::Union(mask) => {
            let choices = union_samples(program, mask)?
                .into_iter()
                .map(|(term, _)| term)
                .collect::<Vec<_>>();
            (
                indices(choices.len()),
                format!("([{}][{key}.toNat]!)", choices.join(", ")),
            )
        }
        Sort::Record(id) => (
            format!("((List.range records{id}.length).map Int.ofNat)"),
            format!("(records{id}[{key}.toNat]!)"),
        ),
        Sort::Array(item) => {
            let arrays = array_samples(program, item);
            let terms = arrays
                .iter()
                .map(|(term, _)| term.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(
                code,
                "def arrays{name} : List ({}) := [{terms}]",
                sort.lean()
            )?;
            (
                indices(arrays.len()),
                format!("(arrays{name}[{key}.toNat]!)"),
            )
        }
    })
}

pub(super) fn support(code: &mut String, format: Model) -> Result<()> {
    // Batch verification must use the Search module compiled alongside
    // its model. Re-reading the source here would mix revisions if the
    // checkout changed during the run.
    if matches!(format, Model::FreshModules | Model::Batch) {
        code.insert_str(0, "import Search\n");
        return Ok(());
    }
    super::library::append(code, "Search", super::MODELS)
}

pub(super) fn emit(code: &mut String, program: &Program, mode: Mode) -> Result<()> {
    for (id, record) in program.records.iter().enumerate() {
        let samples = record.samples(id);
        let values = samples
            .iter()
            .map(|(term, _)| term.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(code, "def records{id} : List Record{id} := [{values}]")?;
    }
    code.push_str("\n#eval Source.Scalar.suggest sourceText declarations\n");
    code.push_str("\ndef probes : List Int := [0, 1, -1, 2, -2");
    for x in program.literals.keys().take(8) {
        write!(code, ", {x}, -{x}, {x} + 1, {x} - 1, -{x} + 1, -{x} - 1")?;
    }
    code.push_str(", 9007199254740992, 9007199254740993, -9007199254740993]\n");
    let strings = text_samples(program);
    let numbers = number_samples(program);
    writeln!(
        code,
        "def numberSamples : List JSNumber := [{}]",
        numbers
            .iter()
            .map(|(term, _)| term.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    )?;
    writeln!(
        code,
        "def numberKeys : List Int := (List.range {}).map Int.ofNat",
        numbers.len()
    )?;
    writeln!(code, "def samples : List (List UInt16) := {strings:?}")?;
    writeln!(
        code,
        "def sampleKeys : List Int := (List.range {}).map Int.ofNat",
        program.strings.len().min(16)
    )?;
    for (i, (_, claim)) in program.claims.iter().enumerate() {
        match claim {
            Obligation::Guard(_) => writeln!(code, "#eval IO.println (hint p{i})")?,
            Obligation::Function {
                implementation,
                contract,
                params,
                result,
            } => {
                let mut domains: Vec<String> = Vec::new();
                // Avoid evaluating an arbitrary computed recursion depth in
                // the optional search. The universal proof is still required.
                let skip = !program.callees[implementation].is_disjoint(&program.recursive);
                if skip && !mode.unique() && !mode.total() {
                    writeln!(code, "#eval IO.println \"ok\"")?;
                    continue;
                }
                let mut args = String::new();
                for (j, &sort) in params.iter().enumerate() {
                    let (keys, value) = domain(
                        code,
                        program,
                        sort,
                        &format!("{i}_{j}"),
                        &format!("xs[{j}]!"),
                        program.recursive.contains(implementation),
                    )?;
                    domains.push(keys);
                    write!(args, " {value}")?;
                }
                let keys = domains.join(", ");
                if skip {
                    writeln!(code, "#eval IO.println \"ok\"")?;
                } else {
                    writeln!(code,
                        "#eval IO.println (probe [{keys}] fun xs => Term.judge (src{implementation}{args}) (src{contract}{args}))"
                    )?;
                    capacity::probe(code, program, i)?;
                }
                if mode.unique() || mode.total() {
                    let (output, value) =
                        domain(code, program, *result, &format!("{i}_out"), "key", false)?;
                    let output = if *result == Sort::Text {
                        "((List.range samples.length).map Int.ofNat)".to_owned()
                    } else {
                        output
                    };
                    if mode.unique() {
                        writeln!(code,
                            "#eval probeUnique {i} [{keys}] {output} (fun key => {value}) (fun xs => src{contract}{args})")?;
                        capacity::probe_post(code, program, i, super::Goal::Unique)?;
                    }
                    if mode.total() {
                        writeln!(code,
                            "#eval probePost {i} [{keys}] {output} (fun xs key => src{contract}{args} {value})")?;
                        capacity::probe_post(code, program, i, super::Goal::Total)?;
                    }
                }
            }
        }
    }
    Ok(())
}

pub(super) fn run(
    work: &Path,
    program: &Program,
    source: &str,
    format: Model,
    mode: Mode,
    runtime: Option<super::Evidence<'_>>,
) -> Result<(Suggestions, Option<super::runtime::Plan>)> {
    let mut code = super::with_options(super::library::probe_preamble(format, runtime.is_some())?);
    support(&mut code, format)?;
    code.push_str(&super::declarations(program, source, super::Phase::Search)?);
    emit(&mut code, program, mode)?;
    if let Some(input) = runtime {
        super::runtime::probe(&mut code, input, format)?;
    }
    let path = work.join("Probe.lean");
    fs::write(&path, &code)?;
    let output = crate::lean_probe(work, &path)
        .map_err(|e| diagnostics::explain(program, &path, &code, &e.to_string()))?;
    let Some(input) = runtime else {
        return Ok((parse(program, mode, &output)?, None));
    };
    let (ordinary, machine) = output
        .split_once("ecma-begin\n")
        .ok_or("missing JavaScript syntax")?;
    let plan = super::runtime::Plan::parse(machine, input, program.manifest.len())?;
    Ok((parse(program, mode, ordinary)?, Some(plan)))
}

pub(super) fn parse(program: &Program, mode: Mode, output: &str) -> Result<Suggestions> {
    let mut hints = Vec::new();
    let mut plans = BTreeMap::new();
    let mut ambiguous = BTreeMap::new();
    let mut partial = BTreeMap::new();
    let mut large = Vec::new();
    for line in output.lines() {
        if let Some((tag @ ("scalar" | "parsed"), syntax)) = line.split_once(' ') {
            let (id, rows) = syntax.split_once(' ').ok_or("missing scalar code")?;
            let id = id.parse::<usize>()?;
            if !program.locations.contains_key(&id)
                || plans
                    .insert(id, direct::Plan::parse(rows, tag == "scalar")?)
                    .is_some()
            {
                return Err("invalid or duplicate scalar declaration".into());
            }
        } else if let Some((tag @ ("boundaryPost" | "boundaryUnique"), raw)) = line.split_once(' ')
        {
            let (id, key) = raw
                .split_once(' ')
                .ok_or("missing specification boundary")?;
            let i = id.parse::<usize>()?;
            let (requested, proposals) = if tag == "boundaryUnique" {
                (mode.unique(), &mut ambiguous)
            } else {
                (mode.total(), &mut partial)
            };
            if !requested
                || !capacity::post_key(key)
                || !matches!(
                    program.claims.get(i),
                    Some((_, Obligation::Function { .. }))
                )
            {
                return Err("invalid specification boundary".into());
            }
            proposals.entry(i).or_insert_with(|| key.to_owned());
        } else if let Some((tag @ ("ambiguous" | "partial"), raw)) = line.split_once(' ') {
            let (id, keys) = raw.split_once(' ').ok_or("missing specification witness")?;
            let i = id.parse::<usize>()?;
            let (requested, proposals) = if tag == "ambiguous" {
                (mode.unique(), &mut ambiguous)
            } else {
                (mode.total(), &mut partial)
            };
            if !requested
                || !matches!(
                    program.claims.get(i),
                    Some((_, Obligation::Function { .. }))
                )
                || proposals.insert(i, keys.to_owned()).is_some()
            {
                return Err("invalid or duplicate specification witness".into());
            }
        } else if let Some((tag, index)) = line
            .split_once(' ')
            .filter(|(tag, _)| capacity::Boundary::parse(tag).is_some())
        {
            large.push((index.parse::<usize>()?, tag));
        } else {
            hints.push(line.to_owned());
        }
    }
    for (index, tag) in large {
        let hint = hints.get_mut(index).ok_or("invalid capacity hint")?;
        if hint == "ok" {
            *hint = tag.to_string();
        }
    }
    if hints.len() != program.claims.len() {
        return Err(format!("unexpected witness search output: {output}").into());
    }
    Ok(Suggestions {
        hints,
        plans,
        ambiguous,
        partial,
    })
}

#[test]
fn symbolic_hints_are_closed_and_concrete_witnesses_take_priority() -> Result<()> {
    let program = crate::program::translate(include_str!("../../../../proofs/ambiguousLimits.ts"))?;
    let rows = "ok\nok\nok\nok\n";
    for (mode, line) in [
        (Mode::Total, "boundaryUnique 0 textCandidate"),
        (Mode::Unique, "boundaryPost 0 textCandidate"),
        (Mode::Exact, "boundaryUnique 4 textCandidate"),
        (Mode::Exact, "boundaryPost 4 arrayInputs"),
        (Mode::Exact, "boundaryUnique 0 string"),
        (Mode::Exact, "boundaryPost 0 textBoth def a"),
        (Mode::Exact, "boundaryPost 0"),
    ] {
        assert!(
            parse(&program, mode, &format!("{rows}{line}")).is_err(),
            "{line}"
        );
    }
    let suggestions = parse(&program, Mode::Exact, &format!(
        "{rows}ambiguous 0 0 1\nboundaryUnique 0 textCandidate\nboundaryPost 0 textCandidate\nboundaryUnique 1 arrayCandidate\nboundaryUnique 1 arrayBoth\n"
    ))?;
    assert_eq!(suggestions.ambiguous[&0], "0 1");
    assert_eq!(suggestions.ambiguous[&1], "arrayCandidate");
    assert_eq!(suggestions.partial[&0], "textCandidate");
    Ok(())
}
