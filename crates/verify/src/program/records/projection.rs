//! Width subtyping of existing records. The Lean proof independently checks
//! both the property types and the exact keys and values of the projection.
use super::{binders, pattern, Field, Literal, Record, Result, Row, Sort};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

impl Field {
    pub(super) fn shape(&self) -> String {
        match self {
            Self::Constant(lit @ Literal::Bool(_)) => format!(".flag {}", lit.lean()),
            Self::Constant(lit @ Literal::Text(_)) => {
                format!(".label ⟨{}, by decide +kernel⟩", lit.lean())
            }
            Self::Input(Sort::Text) => ".text".into(),
            Self::Input(Sort::Bool) => ".boolean".into(),
            Self::Input(Sort::Number) => ".number".into(),
            Self::Input(Sort::Big) => ".big".into(),
            _ => unreachable!(),
        }
    }

    fn payload(&self, j: usize) -> String {
        match self {
            Self::Constant(v) => v.lean(),
            Self::Input(_) => format!("a{j}"),
        }
    }
}

// A leaf is a target constructor and its argument list. Split only
// boolean fields mentioned by a still viable target literal.
struct Route {
    value: String,
    tests: BTreeSet<usize>,
}

fn route(source: &Row, to: &Record, choices: &mut BTreeMap<&'static str, bool>) -> Option<Route> {
    let mut split = None;
    'row: for (variant, target) in to.rows.iter().enumerate() {
        let mut unknown = None;
        for (&name, ty) in target {
            let Some(field) = source.get(name) else {
                continue 'row;
            };
            match ty {
                Field::Input(t) if *t == field.sort() => {}
                Field::Constant(_) if field == ty => {}
                Field::Constant(Literal::Bool(b)) if *field == Field::Input(Sort::Bool) => {
                    match choices.get(name) {
                        Some(value) if value != b => continue 'row,
                        Some(_) => {}
                        None => {
                            unknown.get_or_insert(name);
                        }
                    }
                }
                _ => continue 'row,
            }
        }
        if let Some(key) = unknown {
            split.get_or_insert(key);
            continue;
        }
        let mut value = format!(".variant{variant}");
        for (j, (name, field)) in source.iter().enumerate() {
            if matches!(target.get(name), Some(Field::Input(_))) {
                value.push(' ');
                value.push_str(&field.payload(j));
            }
        }
        return Some(Route {
            value,
            tests: BTreeSet::new(),
        });
    }
    let tag = split?;
    let j = source.keys().position(|&name| name == tag)?;
    choices.insert(tag, true);
    let yes = route(source, to, choices)?;
    choices.insert(tag, false);
    let no = route(source, to, choices)?;
    choices.remove(tag);
    let mut tests = yes.tests;
    tests.extend(no.tests);
    tests.insert(j);
    Some(Route {
        value: format!("(if a{j} then {} else {})", yes.value, no.value),
        tests,
    })
}

pub(in crate::program) struct Conversion {
    variants: Vec<Option<Route>>,
}

impl Conversion {
    pub(super) fn new(source: &Record, target: &Record) -> Self {
        Self {
            variants: source
                .rows
                .iter()
                .map(|row| route(row, target, &mut BTreeMap::new()))
                .collect(),
        }
    }

    fn total(&self) -> bool {
        self.variants.iter().all(Option::is_some)
    }

    pub(super) fn apply(
        &self,
        s: usize,
        t: usize,
        term: &str,
        active: Option<&[usize]>,
    ) -> Result<String> {
        if self.total() {
            return Ok(format!("(Term.unary {term} cast{s}_{t})"));
        }
        for (k, variant) in self.variants.iter().enumerate() {
            if variant.is_none() && active.is_none_or(|rows| rows.contains(&k)) {
                return Err(format!(
                    "Record{s} variant {k} cannot be projected to Record{t}"
                ));
            }
        }
        Ok(format!("(Term.bind {term} cast{s}_{t})"))
    }

    fn emit(&self, source: &Record, s: usize, t: usize) -> String {
        let total = self.total();
        let mut def = if total {
            format!(
                "def cast{s}_{t} : Record{s} → Record{t} := layout{s}.project layout{t}
theorem projection{s}_{t} (x : Record{s}) :
    layout{s}.Projects layout{t} x (cast{s}_{t} x) :=
  layout{s}.projects layout{t} (by decide +kernel) (by decide +kernel) x\n"
            )
        } else {
            format!(
                "def cast{s}_{t} : Record{s} → Term Record{t} := layout{s}.checked layout{t}
theorem projection{s}_{t} (x : Record{s}) (y : Record{t}) :
    (cast{s}_{t} x).execute = .ok y ↔
      (∀ o, Structural.Models (layout{s}.active x) o → Structural.InUnion layout{t}.rows o) ∧
      Source.Scalar.Row.visible (layout{s}.object x) (layout{t}.view y) :=
  Source.Scalar.Schema.checked_iff (by decide +kernel) exclusive{t} x y
theorem checked_branch{s}_{t} {{test : Structural.Test}} {{b : Bool}} {{rows : List Structural.Shape}}
    (branch : test.select b layout{s}.rows = some rows) :
    layout{t}.acceptsOn rows = true ↔
      ∀ v : Record{s}, layout{s}.Valid v →
        Structural.Test.eval (Structural.actual (layout{s}.object v)) test = some b →
        ∃ y, (cast{s}_{t} v).execute = .ok y ∧ layout{t}.Valid y ∧
          (layout{t}.view y).Sublist (layout{s}.view v) :=
  Source.Scalar.Schema.checked_branch_iff (by decide +kernel) (by decide +kernel) branch\n"
            )
        };
        def.push_str(&format!(
            "@[local simp] theorem cast{s}_{t}_ite (p : Prop) [Decidable p] (x y : Record{s}) :
    cast{s}_{t} (if p then x else y) = (if p then cast{s}_{t} x else cast{s}_{t} y) :=
  by split <;> rfl\n"
        ));
        for (k, (row, route)) in source.rows.iter().zip(&self.variants).enumerate() {
            def.push_str(&format!(
                "@[local simp] theorem cast{s}_{t}_{k}{} :
    cast{s}_{t} ({}) = ",
                binders(row),
                pattern(k, row)
            ));
            if let Some(route) = route {
                if total {
                    def.push_str(&route.value);
                } else {
                    def.push_str(&format!("Term.ret ({})", route.value));
                }
                def.push_str(" := by ");
                for j in &route.tests {
                    def.push_str(&format!("cases a{j} <;> "));
                }
                def.push_str("rfl\n");
            } else {
                def.push_str("Term.fail .projection := by rfl\n");
            }
        }
        def
    }
}

// Instantiate the general path-independence proof where the file uses
// both a direct cast and a two-step conversion to the same record.
pub(in crate::program) fn projections(
    definitions: &mut String,
    records: &[Record],
    casts: &BTreeMap<(usize, usize), Conversion>,
) -> Vec<String> {
    let mut audits = Vec::new();
    for (id, record) in records.iter().enumerate() {
        audits.extend([format!("exclusive{id}"), format!("project_self{id}")]);
        for i in 0..record.properties.len() {
            audits.extend([
                format!("property_tags{id}_{i}"),
                format!("readable{id}_{i}"),
            ]);
        }
        if record.discriminant.is_some() {
            audits.extend((0..record.rows.len()).map(|k| format!("discr{id}_{k}")));
        }
    }
    let mut total = BTreeSet::new();
    for (&(s, t), plan) in casts {
        if plan.total() {
            total.insert((s, t));
        } else {
            audits.push(format!("checked_branch{s}_{t}"));
        }
        definitions.push_str(&plan.emit(&records[s], s, t));
        audits.push(format!("projection{s}_{t}"));
    }
    for &(s, t) in &total {
        for &(_, u) in total.range((t, 0)..=(t, usize::MAX)) {
            if total.contains(&(s, u)) {
                let name = format!("project_path{s}_{t}_{u}");
                writeln!(
                    definitions,
                    "theorem {name} (x : Record{s}) :
    cast{t}_{u} (cast{s}_{t} x) = cast{s}_{u} x :=
  layout{s}.project_trans layout{t} layout{u}
    (by decide +kernel) (by decide +kernel) exclusive{u} x"
                )
                .expect("writing to a string");
                audits.push(name);
            }
        }
    }
    audits
}
