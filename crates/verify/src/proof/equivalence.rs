//! Compare two independently reconstructed source programs. Names and
//! signatures are checked in Lean, including the negative cases. Search
//! proposes inputs only. Agreement always quantifies over the full domain.
mod audit;
mod emitted;
mod projects;
mod refinement;
use crate::project::Project;
use audit::Review;
use classification::Status;

use super::{
    arguments::Arguments, audited_all, classification, coverage, declarations, diagnostics, direct,
    initial_audits, lean, model, samples::example, search, specification, typing, verification,
    Evidence, Mode, Model, Obligation, Program, Result, Sort,
};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::path::Path;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Relation {
    Equivalent,
    Refinement,
}

impl Relation {
    fn statement(self) -> &'static str {
        match self {
            Self::Equivalent => EQUIVALENT,
            Self::Refinement => refinement::REFINES,
        }
    }

    fn negative(self) -> &'static str {
        match self {
            Self::Equivalent => "source_different",
            Self::Refinement => "source_not_refined",
        }
    }
}

pub(crate) struct Comparison {
    pub certificate: String,
    pub difference: Option<String>,
    pub unknown: Vec<String>,
    pub export_changes: Vec<String>,
}

#[derive(Clone, Copy)]
struct Side<'a> {
    program: &'a Program,
    source: &'a str,
    namespace: &'static str,
}

impl Side<'_> {
    fn begin(self, code: &mut String, phase: super::Phase) -> Result<()> {
        writeln!(code, "namespace {}", self.namespace)?;
        // Keep the two sets of simplification rules independent while
        // verifying each side. Both scopes are opened for the comparison.
        code.push_str(
            &declarations(self.program, self.source, phase)?
                .replace("@[local simp]", "@[scoped simp]"),
        );
        Ok(())
    }

    fn end(self, code: &mut String) -> Result<()> {
        writeln!(code, "end {}\n", self.namespace)?;
        Ok(())
    }

    fn prove(
        self,
        code: &mut String,
        audits: &mut Vec<String>,
        output: &str,
        evidence: Evidence<'_>,
    ) -> Result<()> {
        let search::Suggestions { hints, plans, .. } =
            search::parse(self.program, Mode::Source, output)?;
        if let Some(i) = hints.iter().position(|h| h != "ok") {
            return Err(format!(
                "{}: verify {} separately before comparing, its contract may fail",
                self.namespace, self.program.claims[i].0
            )
            .into());
        }
        self.begin(code, super::Phase::Certificate)?;
        let mut local = initial_audits(self.program);
        let translated = direct::emit(code, self.program, &plans, &mut local)?;
        if !translated.is_empty() {
            return Err(format!(
                "{}: comparison requires direct source verification for {}",
                self.namespace,
                translated.join(", ")
            )
            .into());
        }
        let tasks = coverage::emit(code, self.program, &translated)?;
        local.extend(["pairing", "source_tasks"].map(str::to_owned));
        verification::emit(code, self.program, &tasks, &classification::initial(&hints))?;
        coverage::file_verdict(code, &mut local, self.program, None)?;
        coverage::source_verdict(code, &mut local, &tasks, &hints)?;
        typing::verified(code, &mut local, &tasks, true)?;
        match evidence {
            Evidence::Source => {}
            Evidence::JavaScript(js) => {
                super::emission::correspondence(code, &mut local, js)?;
                super::emission::consequences(code, &mut local, true, false, false);
            }
            Evidence::Project(input, outputs) => {
                super::project::correspondence(code, &mut local, input)?;
                super::project::consequences(code, &mut local, true, false);
                if let Some(outputs) = outputs {
                    super::project::emission(code, &mut local, outputs)?;
                    super::project::emitted_results(code, &mut local, true, false);
                }
            }
        }
        self.end(code)?;
        audits.extend(
            local
                .into_iter()
                .map(|name| format!("{}.{name}", self.namespace)),
        );
        Ok(())
    }

    fn index(self, name: &str) -> Option<usize> {
        self.program.claims.iter().position(|(n, _)| n == name)
    }
}

#[derive(Clone, Copy)]
struct Pair<'a> {
    relation: Relation,
    old: Side<'a>,
    new: Side<'a>,
}

impl Pair<'_> {
    fn same_type(&self, x: Sort, y: Sort) -> bool {
        match (x, y) {
            (Sort::Array(a), Sort::Array(b)) => self.same_type(a.sort(), b.sort()),
            (Sort::Record(a), Sort::Record(b)) => {
                self.old.program.records[a] == self.new.program.records[b]
            }
            (Sort::Labels(a), Sort::Labels(b)) => {
                self.old.program.labels[a] == self.new.program.labels[b]
            }
            (a, b) => a == b,
        }
    }

    fn same_signature(&self, i: usize, j: usize) -> bool {
        match (&self.old.program.claims[i].1, &self.new.program.claims[j].1) {
            (
                Obligation::Function {
                    params: ps,
                    result: r,
                    ..
                },
                Obligation::Function {
                    params: qs,
                    result: s,
                    ..
                },
            ) => {
                ps.len() == qs.len()
                    && self.same_type(*r, *s)
                    && ps.iter().zip(qs).all(|(x, y)| self.same_type(*x, *y))
            }
            (Obligation::Guard(_), Obligation::Guard(_)) => true,
            _ => false,
        }
    }

    fn search(&self, work: &Path, prelude: &str, format: Model) -> Result<String> {
        let mut code = prelude.to_owned();
        search::support(&mut code, format)?;
        for side in [self.old, self.new] {
            side.begin(&mut code, super::Phase::Search)?;
            search::emit(&mut code, side.program, Mode::Source)?;
            side.end(&mut code)?;
            writeln!(
                code,
                "#eval IO.println \"END {} satisfiability\"",
                side.namespace
            )?;
        }
        code.push_str(match self.relation {
            Relation::Equivalent => "open Original Source.Comparison\n",
            Relation::Refinement => "open Replacement Source.Comparison\nopen scoped Original\n",
        });
        for (i, (name, old)) in self.old.program.claims.iter().enumerate() {
            let Some(j) = self.new.index(name) else {
                continue;
            };
            if !self.same_signature(i, j) {
                continue;
            }
            match (old, &self.new.program.claims[j].1) {
                (Obligation::Guard(_), Obligation::Guard(_)) => {
                    writeln!(code, "#eval do")?;
                    for tag in ["str", "big", "num", "bool", "sym", "null", "undef"] {
                        writeln!(code, "  if observation Original.p{i} .{tag} ≠ observation Replacement.p{j} .{tag} then
    IO.println \"different {i} {tag}\"
    return")?;
                    }
                }
                (Obligation::Function { .. }, Obligation::Function { .. })
                    if self.relation == Relation::Refinement =>
                {
                    refinement::search(&mut code, self, i, j)?;
                }
                (
                    Obligation::Function {
                        implementation: a,
                        params,
                        ..
                    },
                    Obligation::Function {
                        implementation: b, ..
                    },
                ) => {
                    let before = self.old.program;
                    let after = self.new.program;
                    if !before.callees[a].is_disjoint(&before.recursive)
                        || !after.callees[b].is_disjoint(&after.recursive)
                    {
                        continue;
                    }
                    let mut domains = Vec::new();
                    let mut args = String::new();
                    for (k, &sort) in params.iter().enumerate() {
                        let (keys, value) = search::domain(
                            &mut code,
                            before,
                            sort,
                            &format!("Diff{i}_{k}"),
                            &format!("xs[{k}]!"),
                            before.recursive.contains(a) || after.recursive.contains(b),
                        )?;
                        domains.push(keys);
                        write!(args, " {value}")?;
                    }
                    let keys = domains.join(", ");
                    writeln!(code, "#eval probeDifferent {i} [{keys}] (fun xs => Original.src{a}{args}) (fun xs => Replacement.src{b}{args})")?;
                }
                _ => return Err("incompatible function kinds".into()),
            }
        }
        let path = work.join("CompareSearch.lean");
        fs::write(&path, &code)?;
        crate::lean_probe(work, &path).map_err(|e| {
            diagnostics::comparison(
                self.old.program,
                self.new.program,
                &path,
                &code,
                &e.to_string(),
            )
            .into()
        })
    }
}

fn parse_differences(output: &str, size: usize) -> Result<BTreeMap<usize, &str>> {
    let mut differences = BTreeMap::new();
    let mut boundaries = BTreeMap::new();
    for line in output.lines() {
        if let Some(rest) = line.strip_prefix("boundaryGap ") {
            let (id, value) = rest.split_once(' ').ok_or("missing boundary witness")?;
            let i = id.parse::<usize>()?;
            let (tag, reason) = value.split_once(' ').ok_or("missing boundary reason")?;
            if i >= size
                || !super::capacity::post_key(tag)
                || !matches!(reason, "no" | "capacity" | "textCapacity")
            {
                return Err("invalid comparison boundary".into());
            }
            boundaries.entry(i).or_insert(value);
            continue;
        }
        let text = line
            .strip_prefix("different ")
            .ok_or("unexpected comparison output")?;
        let (id, keys) = text.split_once(' ').unwrap_or((text, ""));
        let i = id.parse::<usize>()?;
        if i >= size || differences.insert(i, keys).is_some() {
            return Err("invalid or duplicate comparison witness".into());
        }
    }
    // A concrete counterexample is easier to read when both exist.
    for (i, hint) in boundaries {
        differences.entry(i).or_insert(hint);
    }
    Ok(differences)
}

fn scalars(name: &str) -> Vec<u32> {
    name.chars().map(u32::from).collect()
}

const HEADER: &str = "def beforeFile : Version := ⟨Original.sourceText, Original.declarations⟩
def afterFile : Version := ⟨Replacement.sourceText, Replacement.declarations⟩
theorem before_verified : Verified beforeFile := ⟨Original.source_typed, Original.canonical⟩
theorem after_verified : Verified afterFile := ⟨Replacement.source_typed, Replacement.canonical⟩
";

const EQUIVALENT: &str = "Source.Equivalent Original.sourceText Replacement.sourceText";

// The certificate names a concrete argument list and proves that both
// calls succeed with distinct results. Counterexample data cannot supply
// Lean syntax, even if a term contains text or a user-defined record.
fn witness(
    code: &mut String,
    program: &Program,
    i: usize,
    j: usize,
    other: usize,
    keys: &str,
) -> Result<String> {
    let Obligation::Function {
        implementation,
        params,
        result,
        ..
    } = &program.claims[i].1
    else {
        return Err("expected a function witness".into());
    };
    let keys = keys.split_whitespace().collect::<Vec<_>>();
    let row = Arguments::concrete(program, params, &keys)?;
    let inputs = row.data();
    let args = row.args();
    let box_value = direct::box_value(*result);
    let valid = row.proof();
    writeln!(code, "theorem result_difference : Difference beforeFile afterFile {implementation} {other} [{inputs}] := by
  refine difference (a := beforeFile) (b := afterFile) {box_value} Original.signature{i}.1 Replacement.signature{j}.1 ({valid})
    (Original.interpret{implementation}{args}) (Replacement.interpret{other}{args}) ?_ ?_
  · decide +kernel
  · intro eq; cases eq")?;
    Ok(format!("different results for ({})", row.display()))
}

impl Pair<'_> {
    fn refute(
        &self,
        code: &mut String,
        audits: &mut Vec<String>,
        i: usize,
        j: usize,
        hint: Option<&&str>,
    ) -> Result<String> {
        let (name, old) = &self.old.program.claims[i];
        let new = &self.new.program.claims[j].1;
        let (x, y) = (old.task(), new.task());
        let (condition, mismatch) = match self.relation {
            Relation::Equivalent => ("Same", "different_signatures"),
            Relation::Refinement => ("Retains", "changed_signature"),
        };
        writeln!(code, "-- obligation {i}")?;
        // Keep each witness local to the change it demonstrates. The
        // first one is also available by the short name in existing clients.
        let offset = audits.len();
        let nested = audits
            .iter()
            .any(|t| matches!(t.as_str(), "result_difference" | "contract_difference"));
        let namespace = if nested {
            writeln!(code, "namespace Change{i}")?;
            format!("Change{i}.")
        } else {
            String::new()
        };
        let (proof, reason) = match (old, new) {
            (Obligation::Guard(_), Obligation::Guard(_)) => {
                let tag = hint.ok_or("missing predicate witness")?;
                let value = example(tag)?;
                (format!("guard_difference (a := beforeFile) (b := afterFile) .{tag} Original.read_guard{i} Replacement.read_guard{j} (by decide +kernel)"),
                 format!("predicate domain or result changed for ({value})"))
            }
            (Obligation::Function { .. }, Obligation::Function { implementation, .. }) => {
                if !self.same_signature(i, j) {
                    (format!("{mismatch} (a := beforeFile) (b := afterFile) Original.signature{i}.1 Replacement.signature{j}.1 (by decide +kernel)"),
                     "signature changed".to_owned())
                } else {
                    let keys = hint.ok_or("missing input witness")?;
                    match self.relation {
                        Relation::Equivalent => {
                            let result =
                                witness(code, self.old.program, i, j, *implementation, keys)?;
                            audits.push("result_difference".to_owned());
                            (format!("{namespace}result_difference.refutes"), result)
                        }
                        Relation::Refinement => {
                            let result = refinement::witness(code, audits, self, i, j, keys)?;
                            (format!("{namespace}contract_difference.refutes"), result)
                        }
                    }
                }
            }
            _ => ("fun h => h".to_owned(), "function kind changed".to_owned()),
        };
        if nested {
            writeln!(code, "end Change{i}")?;
            for name in &mut audits[offset..] {
                *name = format!("Change{i}.{name}");
            }
        }
        writeln!(
            code,
            "theorem changed{i} : ¬ {condition} beforeFile afterFile ({x}) ({y}) :=
  {proof}
-- end obligation"
        )?;
        audits.push(format!("changed{i}"));
        Ok(format!("{name}: {reason}"))
    }
}

fn prove_agreement(
    code: &mut String,
    program: &Program,
    i: usize,
    j: usize,
    replacement: &Program,
) -> Result<()> {
    let old = &program.claims[i].1;
    let new = &replacement.claims[j].1;
    writeln!(
        code,
        "-- obligation {i}
theorem agree{i} : Same beforeFile afterFile ({}) ({}) := by",
        old.task(),
        new.task()
    )?;
    match (old, new) {
        (Obligation::Guard(_), Obligation::Guard(_)) => {
            writeln!(code, "  exact (guards (a := beforeFile) (b := afterFile) Original.read_guard{i} Replacement.read_guard{j}).mpr (by decide +kernel)")?;
        }
        (
            Obligation::Function {
                implementation: a,
                params,
                result,
                ..
            },
            Obligation::Function {
                implementation: b, ..
            },
        ) => {
            writeln!(
                code,
                "  refine same_functions before_verified after_verified (by decide +kernel)
    (by decide +kernel) Original.signature{i}.1 Replacement.signature{j}.1 ?_"
            )?;
            let mut args = String::new();
            let mut binders = String::new();
            let mut guards = String::new();
            let mut split = String::new();
            let mut cases = String::new();
            for (k, &sort) in params.iter().enumerate() {
                let name = format!("x{k}");
                write!(args, " {name}")?;
                specification::bind(&mut binders, &mut split, program, &name, sort)?;
                if super::input_condition(program, sort, "").is_some() {
                    write!(guards, " valid_{name}")?;
                }
                if matches!(
                    sort,
                    Sort::Text | Sort::Bool | Sort::Array(_) | Sort::Number
                ) {
                    write!(cases, " | cases {name} <;> simp_all <;> grind")?;
                }
            }
            if !binders.is_empty() {
                writeln!(code, "  intro{binders}")?;
            }
            let boxed = direct::box_value(*result);
            writeln!(code, "  refine of_values {boxed} (Original.interpret{a}{args}) (Replacement.interpret{b}{args}) ?_")?;
            let recursive = program.recursive.contains(a)
                || replacement.recursive.contains(b)
                || !program.callees[a].is_disjoint(&program.recursive)
                || !replacement.callees[b].is_disjoint(&replacement.recursive);
            if !recursive {
                // Erase source annotations with their checked equations
                // before comparing values. Direct reduction can otherwise
                // revisit both complete token streams for a closed literal.
                writeln!(code, "  try (simp <;> rfl')")?;
            }
            if program.folds.contains_key(a) && replacement.folds.contains_key(b) {
                writeln!(
                    code,
                    "  all_goals
    rw [Original.lower{a}, Replacement.lower{b}]
    unfold Original.f{a} Replacement.f{b}"
                )?;
                if params.len() == 1 {
                    writeln!(
                        code,
                        "    apply Outcome.start_values
    · simp <;> grind"
                    )?;
                } else {
                    writeln!(code, "    apply Outcome.fold_values")?;
                }
                writeln!(code, "    intro acc item")?;
                let Some(&Sort::Array(item)) = params.last() else {
                    return Err("missing fold argument".into());
                };
                for (name, sort) in [("acc", *result), ("item", item.sort())] {
                    if let Sort::Record(id) = sort {
                        writeln!(code, "  all_goals cases {name} using Record{id}.split")?;
                    }
                }
            } else if program.recursive.contains(a) && replacement.recursive.contains(b) {
                writeln!(
                    code,
                    "  all_goals
    rw [Original.lower{a}, Replacement.lower{b}]
    unfold Original.f{a} Replacement.f{b}
    apply Outcome.descend_values
    · intro n base; simp_all <;> grind
    · intro n positive u v same; simp_all (config := {{contextual := true}}) <;> grind"
                )?;
            } else {
                // Independently proved postconditions often characterize a
                // caller even when both callee bodies are recursive.
                writeln!(
                    code,
                    "  all_goals try
    have oldSpec := Original.checked{i}{args}{guards}
    have newSpec := Replacement.checked{j}{args}{guards}
    simp (config := {{contextual := true}}) [Outcome.meets_iff, Outcome.check] at * <;> grind"
                )?;
            }
            writeln!(
                code,
                "{split}  all_goals simp_all (config := {{contextual := true}}) <;>
    (first | grind{cases} | (repeat' (split <;> simp_all)) <;> grind)"
            )?;
        }
        _ => return Err("incompatible function kinds".into()),
    }
    code.push_str("-- end obligation\n");
    Ok(())
}

impl Pair<'_> {
    fn compare(
        &self,
        code: &mut String,
        audits: &mut Vec<String>,
        hints: &BTreeMap<usize, &str>,
        review: &Review,
    ) -> Result<Option<String>> {
        code.push_str(match self.relation {
            Relation::Equivalent => "open Source.Comparison Original\nopen scoped Replacement\n",
            Relation::Refinement => "open Source.Comparison Replacement\nopen scoped Original\n",
        });
        code.push_str(HEADER);
        audits.extend(["before_verified", "after_verified"].map(str::to_owned));
        let mut links = Vec::new();
        let mut errors = Vec::new();
        for (i, (name, _)) in self.old.program.claims.iter().enumerate() {
            let Some(j) = self.new.index(name) else {
                errors.push(format!("{name}: function removed"));
                continue;
            };
            match review.states[i] {
                Status::Refuted => errors.push(self.refute(code, audits, i, j, hints.get(&i))?),
                Status::Proved => links.push((i, j)),
                Status::Unknown => {}
            }
        }
        for &j in &review.additions {
            errors.push(format!("{}: function added", self.new.program.claims[j].0));
        }
        let mut rows = String::new();
        let mut laws = String::new();
        for (i, j) in links {
            let (name, before) = &self.old.program.claims[i];
            let after = &self.new.program.claims[j].1;
            let law = match self.relation {
                Relation::Equivalent => {
                    prove_agreement(code, self.old.program, i, j, self.new.program)?;
                    format!("agree{i}")
                }
                Relation::Refinement => {
                    refinement::prove(code, self, i, j)?;
                    format!("retain{i}")
                }
            };
            write!(laws, "{law}, ")?;
            audits.push(law);
            writeln!(
                rows,
                "  ⟨{:?}, {}, {}⟩,",
                scalars(name),
                before.task(),
                after.task()
            )?;
        }
        if review.failed() {
            review.conclude(self, code, audits)?;
            return Ok(Some(errors.join("\n")));
        }
        writeln!(code, "def links : List Link := [\n{rows}]")?;
        if self.relation == Relation::Refinement {
            refinement::conclude(code, audits, &laws)?;
            return Ok(None);
        }
        writeln!(
            code,
            "theorem links_cover : Covers beforeFile afterFile links := by decide +kernel
theorem source_equivalent : {EQUIVALENT} :=
  (equivalent_iff before_verified after_verified links_cover).mpr ⟨{laws}trivial⟩
theorem source_replacement {{input output : Source.Scalar.Kind}} {{xs : List Source.Stage}}
    (chain : Source.Pipeline Original.sourceText Original.declarations input xs output) :
    ∃ ys, Matches beforeFile afterFile xs ys ∧
      Source.Pipeline Replacement.sourceText Replacement.declarations input ys output ∧
      Source.Preserves beforeFile afterFile input xs ys :=
  Source.Equivalent.retarget (a := beforeFile) (b := afterFile) source_equivalent before_verified.2 after_verified.2 chain
theorem source_preserves_client {{output : Source.Scalar.Kind}} {{c : Source.Client}}
    (typed : Source.Client.Typed beforeFile output c) :
    Source.Client.Typed afterFile output c ∧ Source.Client.run beforeFile c = Source.Client.run afterFile c :=
  Source.Equivalent.client (a := beforeFile) (b := afterFile) source_equivalent before_verified.2 after_verified.2 typed"
        )?;
        audits.extend(
            [
                "links_cover",
                "source_equivalent",
                "source_replacement",
                "source_preserves_client",
            ]
            .map(str::to_owned),
        );
        Ok(None)
    }
}

pub(super) fn verify(
    work: &Path,
    old: (&Program, &str),
    new: (&Program, &str),
    format: Model,
    relation: Relation,
    with_js: bool,
) -> Result<Comparison> {
    verify_pair(work, old, new, format, relation, with_js, None)
}

pub(crate) fn verify_projects(
    work: &Path,
    old: (&Program, &Project),
    new: (&Program, &Project),
    format: Model,
    relation: Relation,
    with_js: bool,
) -> Result<Comparison> {
    verify_pair(
        work,
        (old.0, &old.1.joined),
        (new.0, &new.1.joined),
        format,
        relation,
        with_js,
        Some([old.1, new.1]),
    )
}

fn verify_pair(
    work: &Path,
    old: (&Program, &str),
    new: (&Program, &str),
    format: Model,
    relation: Relation,
    with_js: bool,
    projects: Option<[&Project; 2]>,
) -> Result<Comparison> {
    let pair = Pair {
        relation,
        old: Side {
            program: old.0,
            source: old.1,
            namespace: "Original",
        },
        new: Side {
            program: new.0,
            source: new.1,
            namespace: "Replacement",
        },
    };
    let mut code = model(format, false)?;
    let output = pair.search(work, &code, format)?;
    let (first, rest) = output
        .split_once("END Original satisfiability\n")
        .ok_or("missing original search results")?;
    let (second, changes) = rest
        .split_once("END Replacement satisfiability\n")
        .ok_or("missing replacement search results")?;
    let mut audits = Vec::new();
    let [original, replacement] = projects.map_or([None, None], |inputs| inputs.map(Some));
    for (side, output, input) in [(pair.old, first, original), (pair.new, second, replacement)] {
        let js;
        let modules;
        let evidence = if let Some(project) = input {
            modules = with_js
                .then(|| crate::project::output::emit(project, work))
                .transpose()?;
            Evidence::Project(project, modules.as_deref())
        } else if with_js {
            let dir = tempfile::tempdir_in(work)?;
            fs::write(dir.path().join("input.ts"), side.source)?;
            js = crate::javascript::emit(dir.path(), side.source)?;
            Evidence::JavaScript(&js)
        } else {
            Evidence::Source
        };
        side.prove(&mut code, &mut audits, output, evidence)?;
    }
    let hints = parse_differences(changes, old.0.claims.len())?;
    let mut review = Review::new(&pair, &hints);
    let interface = match projects {
        Some(inputs) => Some(emitted::Interface::Project(inputs, with_js)),
        None if with_js => Some(emitted::Interface::Module),
        None => None,
    };
    let start = code.len();
    let fixed = audits.len();
    loop {
        code.truncate(start);
        audits.truncate(fixed);
        let difference = pair.compare(&mut code, &mut audits, &hints, &review)?;
        let end = code.len();
        let export_changes = if let Some(interface) = interface {
            interface.compare(&pair, &mut code, &mut audits, difference.is_some())?
        } else {
            Vec::new()
        };
        for name in &audits {
            writeln!(code, "#print axioms {name}")?;
        }
        let path = work.join("Comparison.lean");
        fs::write(&path, &code)?;
        let checked = match lean(work, &path, &[]) {
            Ok(output) => output,
            Err(error) => {
                let message = error.to_string();
                if review.failed()
                    && classification::inconclusive(
                        &path,
                        &code,
                        start..end,
                        &message,
                        &mut review.states,
                    )
                {
                    continue;
                }
                return Err(diagnostics::comparison(old.0, new.0, &path, &code, &message).into());
            }
        };
        if !audited_all(&checked, &audits) {
            return Err(format!("unexpected comparison dependencies: {checked}").into());
        }
        let unknown = old
            .0
            .claims
            .iter()
            .zip(&review.states)
            .filter(|(_, status)| **status == Status::Unknown)
            .map(|((name, _), _)| name.clone())
            .collect();
        return Ok(Comparison {
            certificate: code,
            difference,
            unknown,
            export_changes,
        });
    }
}

#[test]
fn comparison_rejects_spurious_witnesses() {
    assert_eq!(parse_differences("different 1\n", 2).unwrap()[&1], "");
    assert_eq!(
        parse_differences("boundaryGap 0 arrayCandidate no\ndifferent 0 no 1 2\n", 2).unwrap()[&0],
        "no 1 2"
    );
    for text in [
        "different 2",
        "different -1",
        "boundaryGap 0 arrayCandidate",
        "boundaryGap 0 textInputs fabricated",
        "boundaryGap 0 bogus no",
        "boundaryGap 2 textBoth no",
        "boundaryGap 0 arrayBoth no 1",
        "different 0 1\ndifferent 0 2",
        "ok",
    ] {
        assert!(parse_differences(text, 2).is_err());
    }
}
