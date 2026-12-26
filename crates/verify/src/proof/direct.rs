//! Independent reading of implementations and contracts by Lean. The
//! executable pass proposes numerical syntax witnesses. Kernel equality
//! against the full source and agreement on arbitrary inputs are mandatory.
use super::{input_condition, Obligation, Program, Result, Sort};
use crate::program::{tags, Loop};
use std::collections::BTreeMap;
use std::fmt::Write;

pub(super) struct Plan {
    rows: String,
    eligible: bool,
}

impl Plan {
    pub fn parse(raw: &str, eligible: bool) -> Result<Self> {
        for row in raw.split(';') {
            for number in row.split(',') {
                if number.is_empty() || !number.bytes().all(|b| b.is_ascii_digit()) {
                    return Err("malformed scalar code".into());
                }
            }
        }
        if !raw.split(';').next().is_some_and(|r| r.contains(',')) {
            return Err("missing scalar code header".into());
        }
        let rows = format!("[[{}]]", raw.replace(';', "],["));
        Ok(Self { rows, eligible })
    }

    fn emit(
        code: &mut String,
        id: usize,
        sig: &Signature,
        result: Sort,
        execution: Option<&Loop>,
        audits: &mut Vec<String>,
    ) -> Result<()> {
        let Signature {
            binders,
            inputs,
            args,
        } = sig;
        writeln!(
            code,
            "theorem interpret{id}{binders} :
    Source.Scalar.invoke sourceText declarations {id} [{inputs}] =
      some ((src{id}{args}).execute.map {}) := by
  unfold Source.Scalar.invoke
  rw [source_library]
  rfl'",
            box_value(result)
        )?;
        if let Some(execution) = execution {
            let (name, binder, evidence) = match execution {
                Loop::ForOf => ("early", String::new(), ""),
                Loop::Captured => ("iterated", String::new(), ""),
                Loop::Counted(index) | Loop::While(index) => {
                    let array = args
                        .split_whitespace()
                        .nth(*index)
                        .ok_or("missing array parameter")?;
                    (
                        if matches!(execution, Loop::While(_)) {
                            "whileLoop"
                        } else {
                            "indexed"
                        },
                        format!(" (bound : {array}.length < NativeArray.limit)"),
                        " bound",
                    )
                }
            };
            writeln!(
                code,
                "theorem {name}{id}{binders}{binder} :
    Source.Scalar.invoke sourceText declarations {id} [{inputs}] =
      (loopExec{id}{args}).map (Except.map {}) := by
  rw [interpret{id}, loop_run{id}{args}{evidence}]
  rfl",
                box_value(result)
            )?;
            audits.push(format!("{name}{id}"));
        }
        Ok(())
    }
}

pub(super) fn constructor(sort: Sort) -> &'static str {
    match sort {
        Sort::Bool => ".bool",
        Sort::Big => ".big",
        Sort::Text => ".str",
        Sort::Number => ".num",
        Sort::Union(_) => ".union",
        Sort::Array(_) => ".array",
        Sort::Labels(_) => ".labels",
        Sort::Record(_) => ".record",
    }
}

fn storage(sort: Sort) -> String {
    match sort {
        Sort::Record(id) => format!("(.record layout{id})"),
        _ => constructor(sort).to_owned(),
    }
}

fn kind(program: &Program, sort: Sort) -> Result<String> {
    if let Sort::Labels(id) = sort {
        let (first, rest) = program.labels[id]
            .split_first()
            .ok_or("empty label domain")?;
        return Ok(format!(
            "(.labels ⟨{first:?}, {rest:?}, by decide +kernel⟩)"
        ));
    }
    if let Sort::Array(element) = sort {
        return Ok(format!("(.array {})", storage(element.sort())));
    }
    if let Sort::Union(mask) = sort {
        let mut items = tags(mask).map(|name| format!("Atom.{name}"));
        let first = items.next().ok_or("empty union")?;
        let rest = items.collect::<Vec<_>>().join(", ");
        return Ok(format!("(.union ⟨{first}, [{rest}]⟩)"));
    }
    Ok(storage(sort))
}

pub(super) fn box_value(sort: Sort) -> String {
    match sort {
        Sort::Labels(_) => "Source.Scalar.Datum.str".into(),
        Sort::Array(element) => format!("(Source.Scalar.Datum.array {})", storage(element.sort())),
        Sort::Record(id) => format!("(Source.Scalar.Datum.record layout{id})"),
        _ => format!("Source.Scalar.Datum{}", constructor(sort)),
    }
}

#[derive(Default)]
struct Signature {
    binders: String,
    inputs: String,
    args: String,
}

impl Signature {
    fn add(&mut self, name: &str, sort: Sort) -> Result<()> {
        write!(self.binders, " ({name} : {})", sort.lean())?;
        if !self.inputs.is_empty() {
            self.inputs.push_str(", ");
        }
        write!(self.inputs, "{} {name}", box_value(sort))?;
        write!(self.args, " {name}")?;
        Ok(())
    }
}

// Keep the source-level judgment as the law in the file when both sides
// were independently parsed. Never substitute a different proof on error.
pub(super) fn emit(
    code: &mut String,
    program: &Program,
    plans: &BTreeMap<usize, Plan>,
    audits: &mut Vec<String>,
    evidence: super::Evidence<'_>,
) -> Result<Vec<String>> {
    // Decode the complete library in source order. The independent pass
    // preserves each unsupported declaration as an explicit empty slot.
    code.push_str("def functions : Source.Scalar.Library := [\n");
    let mut available = Vec::new();
    for id in program.locations.keys() {
        if let Some(plan) = plans.get(id) {
            writeln!(code, "  (Source.Scalar.decode {}, none),", plan.rows)?;
            if plan.eligible {
                available.push(id);
            }
        } else if program
            .claims
            .iter()
            .any(|(_, c)| matches!(c, Obligation::Guard(index) if index == id))
        {
            writeln!(code, "  (none, some pred{id}),")?;
        } else {
            code.push_str("  (none, none),\n");
        }
    }
    code.push_str("]\n");
    if let super::Evidence::JavaScript(js) = evidence {
        super::emission::correspondence(code, audits, js)?;
    } else {
        code.push_str("theorem source_library : Source.Scalar.library sourceText declarations = some functions := by decide +kernel\n");
    }
    writeln!(code, "theorem source_available : Source.Scalar.available functions declarations = {available:?} := by decide +kernel")?;
    audits.extend(["source_library".to_owned(), "source_available".to_owned()]);
    let mut translated = Vec::new();
    for (i, (name, claim)) in program.claims.iter().enumerate() {
        let Obligation::Function {
            implementation,
            contract,
            params,
            result: output,
        } = claim
        else {
            continue;
        };
        writeln!(code, "-- obligation {i}")?;
        let (Some(_), Some(_)) = (
            plans.get(implementation).filter(|p| p.eligible),
            plans.get(contract).filter(|p| p.eligible),
        ) else {
            translated.push(name.clone());
            writeln!(
                code,
                "def spec{i} : Prop := termSpec{i}
theorem bridge{i} : claim{i} ↔ spec{i} := term_bridge{i}"
            )?;
            continue;
        };
        let mut sig = Signature::default();
        let mut ordered = String::new();
        let mut guards = String::new();
        for (j, &sort) in params.iter().enumerate() {
            sig.add(&format!("x{j}"), sort)?;
            write!(ordered, " x{j}")?;
            if input_condition(program, sort, "").is_some() {
                write!(ordered, " valid{j}")?;
                write!(guards, " valid{j}")?;
            }
        }
        let kinds = params
            .iter()
            .copied()
            .map(|sort| kind(program, sort))
            .collect::<Result<Vec<_>>>()?
            .join(", ");
        let result = kind(program, *output)?;
        Plan::emit(
            code,
            *implementation,
            &sig,
            *output,
            program.operational_loops.get(implementation),
            audits,
        )?;
        let judge = format!(
            "Source.Scalar.judge sourceText declarations {implementation} {contract} [{}]",
            sig.inputs
        );
        let binders = sig.binders.clone();
        let args = sig.args.clone();
        sig.add("r", *output)?;
        Plan::emit(
            code,
            *contract,
            &sig,
            Sort::Bool,
            program.operational_loops.get(contract),
            audits,
        )?;
        writeln!(
            code,
            "theorem evaluation{i}{binders} :
    {judge} = some (Term.judge (src{implementation}{args}) (src{contract}{args})) :=
  Source.Scalar.judge_agrees (post := src{contract}{args}) (interpret{implementation}{args})
    (fun r => interpret{contract}{args} r)
theorem scalar{i}{binders} :
    Term.Satisfies (src{implementation}{args}) (src{contract}{args}) ↔ {judge} = some .accepted := by
  rw [evaluation{i}, Option.some.injEq, Term.accepted_iff]
def spec{i} : Prop := Source.Scalar.All [{kinds}] fun vs =>
  Source.Scalar.judge sourceText declarations {implementation} {contract} vs = some .accepted
theorem bridge{i} : claim{i} ↔ spec{i} := by
  rw [term_bridge{i}]
  constructor
  · intro h{ordered}
    exact (scalar{i}{args}).mp (h{args}{guards})
  · intro h{args}{guards}
    exact (scalar{i}{args}).mpr (h{ordered})
theorem signature{i} :
    Source.Scalar.signatureOf sourceText declarations {implementation} = some ([{kinds}], {result}) ∧
    Source.Scalar.signatureOf sourceText declarations {contract} = some ([{kinds}] ++ [{result}], .bool) := by
  constructor
  · unfold Source.Scalar.signatureOf Source.Scalar.read
    rw [source_library]
    decide +kernel
  · unfold Source.Scalar.signatureOf Source.Scalar.read
    rw [source_library]
    decide +kernel
theorem aligned{i} : spec{i} ↔ Source.Law sourceText declarations (.pair {implementation} {contract}) :=
  Source.Scalar.pair_iff signature{i}.1 signature{i}.2"
        )?;
        audits.push(format!("scalar{i}"));
        audits.push(format!("aligned{i}"));
    }
    Ok(translated)
}

pub(super) fn concrete_domain(sort: Sort) -> &'static str {
    match sort {
        Sort::Big | Sort::Bool => "",
        _ => " (by decide +kernel)",
    }
}

pub(super) fn concrete_inputs(params: &[Sort]) -> String {
    params.iter().rev().fold(".nil".to_owned(), |proof, &sort| {
        format!("{} _{} ({proof})", constructor(sort), concrete_domain(sort))
    })
}

pub(super) fn counterexample(
    code: &mut String,
    i: usize,
    claim: &Obligation,
    args: &str,
    verdict: &str,
) -> Result<()> {
    let Obligation::Function {
        implementation,
        contract,
        params,
        result,
    } = claim
    else {
        return Err("expected a function for an evaluation witness".into());
    };
    let mut sig = Signature::default();
    // Use binders for the data, with a local definition so that actual
    // arguments need only be rendered once, including UTF-16 arrays.
    let proof = concrete_inputs(params);
    for (j, &sort) in params.iter().enumerate() {
        sig.add(&format!("x{j}"), sort)?;
    }
    let witness = if verdict.starts_with(".implementation ") {
        format!("Source.Scalar.implementation_fault signature{i}.1 signature{i}.2 ({proof}) ?_")
    } else {
        let output = constructor(*result);
        let valid = concrete_domain(*result);
        format!(
            "⟨⟨_, _, signature{i}.1, signature{i}.2, {proof},
    Source.Scalar.produces (interpret{implementation}{args}) (fun _ => {output} _{valid} .nil)⟩,
    by decide, Source.Scalar.judge_iff.mp ?_⟩"
        )
    };
    writeln!(code,
        "def exampleInputs{i}{} : List Source.Scalar.Datum := [{}]
theorem source_cause{i} : Source.Scalar.Counterexample sourceText declarations {implementation} {contract}
    (exampleInputs{i}{args}) ({verdict}) := by
  refine {witness}
  unfold exampleInputs{i}
  rw [evaluation{i}, cause{i}]",
        sig.binders, sig.inputs
    )?;
    Ok(())
}

#[test]
fn syntax_witnesses_are_numeric_only() {
    for input in [
        "",
        "0",
        "0,0;2,3;",
        "0,0;7,,2",
        "3,0;5,-1",
        "0,0;0,8]\n#eval 1",
        "0;1",
    ] {
        assert!(Plan::parse(input, false).is_err(), "{input}");
    }
    assert_eq!(
        Plan::parse("1,0;2,99", true).unwrap().rows,
        "[[1,0],[2,99]]"
    );
}
