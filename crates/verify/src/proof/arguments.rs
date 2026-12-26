//! The data argument, its rendering, and domain evidence must refer to
//! the same value in both a symbolic probe and a checked certificate.
use crate::program::tags;
use crate::proof::{direct, display_text, input_condition, union_samples, Program, Result, Sort};
use std::fmt::Write;

fn long_text(program: &Program, sort: Sort, var: &str) -> Option<(String, String)> {
    let shown = "string(length 9007199254740991)";
    match sort {
        Sort::Text => Some((var.to_owned(), shown.to_owned())),
        Sort::Union(mask) if tags(mask).any(|tag| tag == "str") => {
            Some((format!("(Value.str {var})"), shown.to_owned()))
        }
        Sort::Record(id) => program.records[id].long_text(id, var, shown),
        Sort::Array(element) => {
            let (v, js) = long_text(program, element.sort(), var)?;
            Some((format!("[{v}, {v}]"), format!("[{js}, {js}]")))
        }
        _ => None,
    }
}

pub(super) fn inhabitant(program: &Program, sort: Sort) -> Result<(String, String)> {
    Ok(match sort {
        Sort::Big => ("(0 : Int)".into(), "0n".into()),
        Sort::Text => ("([] : List UInt16)".into(), "\"\"".into()),
        Sort::Bool => ("false".into(), "false".into()),
        Sort::Number => ("(JSNumber.ord 0)".into(), "0".into()),
        Sort::Labels(id) => {
            let label = &program.labels[id][0];
            (format!("({label:?} : List UInt16)"), display_text(label))
        }
        Sort::Record(id) => program.records[id].samples(id).remove(0),
        Sort::Union(mask) => union_samples(program, mask)?.remove(0),
        Sort::Array(item) => (format!("([] : List ({}))", item.sort().lean()), "[]".into()),
    })
}

#[derive(Clone, Copy)]
pub(super) enum Scope {
    All,
    Inputs,
    Candidate,
    Both,
}

// A candidate may be much larger than any output of the implementation.
// Try just the candidate first, then just the inputs, then both together.
pub(super) const POST_LIMITS: [(&str, bool, Scope); 6] = [
    ("textCandidate", true, Scope::Candidate),
    ("textInputs", true, Scope::Inputs),
    ("textBoth", true, Scope::Both),
    ("arrayCandidate", false, Scope::Candidate),
    ("arrayInputs", false, Scope::Inputs),
    ("arrayBoth", false, Scope::Both),
];

pub(super) struct Argument {
    pub sort: Sort,
    pub term: String,
    pub shown: String,
    evidence: String,
}

impl Argument {
    pub fn concrete(sort: Sort, (term, shown): (String, String)) -> Self {
        // The two files may assign different local record aliases to
        // the same schema. Specify the candidate's own instance explicitly.
        let evidence = match sort {
            Sort::Record(id) => format!(" (by change Record{id}.Valid {term}; decide +kernel)"),
            Sort::Array(crate::program::Element::Record(id)) => format!(
                " (by change ({term}.length < 4294967296 ∧ ∀ e ∈ {term}, Record{id}.Valid e); decide +kernel)"
            ),
            _ => direct::concrete_domain(sort).to_owned(),
        };
        Self {
            sort,
            term,
            shown,
            evidence,
        }
    }

    pub fn boxed(&self) -> String {
        format!("{} {}", direct::box_value(self.sort), self.term)
    }

    pub fn domain(&self) -> String {
        format!("{} _{}", direct::constructor(self.sort), self.evidence)
    }
}

pub(super) struct Arguments(pub Vec<Argument>);

impl Arguments {
    pub fn concrete(program: &Program, params: &[Sort], keys: &[&str]) -> Result<Self> {
        if params.len() != keys.len() {
            return Err("invalid comparison input count".into());
        }
        let values = params
            .iter()
            .zip(keys)
            .map(|(&sort, key)| {
                let value = super::refutation::concrete(program, sort, key)?;
                Ok(Argument::concrete(sort, value))
            })
            .collect::<Result<_>>()?;
        Ok(Self(values))
    }

    pub fn args(&self) -> String {
        self.0.iter().map(|arg| format!(" {}", arg.term)).collect()
    }

    pub fn display(&self) -> String {
        self.0
            .iter()
            .map(|arg| arg.shown.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn evidence(&self) -> String {
        self.0.iter().map(|arg| arg.evidence.as_str()).collect()
    }

    pub fn data(&self) -> String {
        self.0
            .iter()
            .map(Argument::boxed)
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn proof(&self) -> String {
        self.0.iter().rev().fold(".nil".to_owned(), |tail, arg| {
            format!("{} ({tail})", arg.domain())
        })
    }
}

pub(super) fn arguments(
    program: &Program,
    params: &[Sort],
    text: bool,
    scope: Scope,
) -> Result<Option<(String, Arguments)>> {
    let mut body = String::new();
    let mut values = Vec::with_capacity(params.len());
    let mut input_used = false;
    let mut result_used = false;
    for (j, &sort) in params.iter().enumerate() {
        let last = j + 1 == params.len();
        let selected = match scope {
            Scope::All | Scope::Both => true,
            Scope::Inputs => !last,
            Scope::Candidate => last,
        };
        let full = if text && selected {
            long_text(program, sort, &format!("x{j}"))
        } else {
            None
        };
        let arg = if let Some((term, shown)) = full {
            writeln!(
                body,
                "obtain ⟨x{j}, size{j}, nonempty{j}, valid{j}⟩ := JSText.maximum"
            )?;
            let evidence = if sort == Sort::Text {
                format!(" valid{j}")
            } else {
                let domain = input_condition(program, sort, &term).ok_or("missing input domain")?;
                format!(" (by change {domain}; simp [size{j}])")
            };
            Argument {
                sort,
                term,
                shown,
                evidence,
            }
        } else if let (false, true, Sort::Array(item)) = (text, selected, sort) {
            let (value, _) = inhabitant(program, item.sort())?;
            let domain = input_condition(program, item.sort(), "e");
            let pred = domain.as_deref().unwrap_or("True");
            writeln!(body, "obtain ⟨x{j}, size{j}, valid{j}⟩ := NativeArray.full (fun (e : {}) => {pred}) {value} (by decide +kernel)", item.sort().lean())?;
            let size = format!("(by change x{j}.length < 4294967296; omega)");
            let evidence = if domain.is_some() {
                format!(" ⟨{size}, valid{j}⟩")
            } else {
                format!(" {size}")
            };
            Argument {
                sort,
                term: format!("x{j}"),
                shown: "array(length 4294967295)".to_owned(),
                evidence,
            }
        } else {
            let concrete = if text && sort == Sort::Bool {
                ("true".into(), "true".into())
            } else {
                inhabitant(program, sort)?
            };
            values.push(Argument::concrete(sort, concrete));
            continue;
        };
        if last {
            result_used = true;
        } else {
            input_used = true;
        }
        values.push(arg);
    }
    let requested = match scope {
        Scope::All => input_used || result_used,
        Scope::Inputs => input_used,
        Scope::Candidate => result_used,
        Scope::Both => input_used && result_used,
    };
    Ok(requested.then_some((body, Arguments(values))))
}
