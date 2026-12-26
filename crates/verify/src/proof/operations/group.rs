//! Contract groups whose individual verdicts can differ. Explicitly bind
//! the whole list of names before accepting even a single verdict.
use super::{effects, integer, program, Feature, Proposal, Result, K};
use std::{collections::BTreeMap, fmt::Write, path::Path};
use tsc_syntax::{NodeArena, NodeId};

pub(super) fn assertion_names(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    if !(1..=2).contains(&items.len()) {
        return Err("expected an assertion and an optional private predicate".into());
    }
    let mut names = Vec::new();
    for (i, &id) in items.iter().enumerate() {
        let assertion = i + 1 == items.len();
        let f = a
            .node(id)
            .as_function_declaration()
            .ok_or("expected a predicate or assertion")?;
        let exported = f.modifiers.is_some_and(
            |mods| matches!(a.node_array(mods).nodes, [id] if a.node(*id).kind == K::ExportKeyword),
        );
        if f.body.is_none()
            || f.type_parameters.is_some()
            || f.asterisk_token.is_some()
            || (assertion && !exported)
            || (!assertion && f.modifiers.is_some())
            || !f
                .r#type
                .and_then(|ty| a.node(ty).as_type_predicate())
                .is_some_and(|predicate| predicate.asserts_modifier.is_some() == assertion)
            || !f
                .parameters
                .is_some_and(|p| a.node_array(p).nodes.len() == 1)
        {
            return Err("expected one exported unary assertion after any private guard".into());
        }
        let name = program::ident(a, f.name)?.to_owned();
        if names.contains(&name) {
            return Err("duplicate assertion name".into());
        }
        names.push(name);
    }
    Ok(names)
}

pub(super) fn namespace_names(
    a: &NodeArena,
    items: &[NodeId],
    commonjs: bool,
) -> Result<Vec<String>> {
    let items = if commonjs {
        let (assignment, declarations) = items.split_last().ok_or("missing export assignment")?;
        if !a
            .node(*assignment)
            .as_export_assignment()
            .is_some_and(|export| {
                export.is_export_equals == Some(true) && export.expression.is_some()
            })
        {
            return Err("expected export = at the end of the module".into());
        }
        declarations
    } else {
        items
    };
    if !commonjs
        && !items
            .iter()
            .any(|&id| a.node(id).kind == K::ModuleDeclaration)
    {
        return Err("expected a namespace".into());
    }
    scoped_names(a, items)
}

pub(super) fn scoped_names(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    let mut todo: Vec<_> = items.iter().rev().map(|&id| (id, String::new())).collect();
    let mut functions = BTreeMap::new();
    let mut contracts = BTreeMap::new();
    let mut names = Vec::new();
    while let Some((id, scope)) = todo.pop() {
        let node = a.node(id);
        if let Some(decl) = node.as_module_declaration() {
            let ns = program::ident(a, decl.name)?;
            let body = decl.body.ok_or("namespace missing a body")?;
            let nested = format!("{scope}{ns}.");
            if let Some(block) = a.node(body).as_module_block() {
                let children = a
                    .node_array(block.statements.ok_or("empty namespace")?)
                    .nodes;
                todo.extend(children.iter().rev().map(|&id| (id, nested.clone())));
            } else if a.node(body).kind == K::ModuleDeclaration {
                todo.push((body, nested));
            } else {
                return Err("expected a namespace block".into());
            }
            continue;
        }
        if let Some(class) = node.as_class_declaration() {
            let ns = program::ident(a, class.name)?;
            if class.type_parameters.is_some() || class.heritage_clauses.is_some() {
                return Err("expected a non-generic namespace class".into());
            }
            let nested = format!("{scope}{ns}.");
            let methods = a
                .node_array(class.members.ok_or("missing class members")?)
                .nodes;
            todo.extend(methods.iter().rev().map(|&id| (id, nested.clone())));
            continue;
        }
        let (id, params, result, exported) = if let Some(f) = node.as_function_declaration() {
            if f.body.is_none() || f.type_parameters.is_some() || f.asterisk_token.is_some()
                || f.modifiers.is_some_and(|mods|
                    !matches!(a.node_array(mods).nodes, [id] if a.node(*id).kind == K::ExportKeyword))
            {
                return Err("unsupported namespace function".into());
            }
            (f.name, f.parameters, f.r#type, f.modifiers.is_some())
        } else if let Some(m) = node.as_method_declaration() {
            if m.body.is_none() || m.type_parameters.is_some() || m.asterisk_token.is_some()
                || m.question_token.is_some() || m.exclamation_token.is_some()
                || !m.modifiers.is_some_and(|mods|
                    matches!(a.node_array(mods).nodes, [id] if a.node(*id).kind == K::StaticKeyword))
            {
                return Err("expected a static method in the merged class".into());
            }
            (m.name, m.parameters, m.r#type, false)
        } else {
            return Err("unexpected namespace member".into());
        };
        let name = program::ident(a, id)?;
        let params = a.node_array(params.ok_or("missing parameters")?).nodes;
        let result = a.node(result.ok_or("missing result type")?).kind;
        if !params.iter().all(|&p| {
            a.node(p)
                .as_parameter()
                .and_then(|p| p.r#type)
                .is_some_and(|ty| a.node(ty).kind == K::BigIntKeyword)
        }) {
            return Err(format!("unsupported namespace signature {scope}{name}").into());
        }
        if let Some(owner) = name.strip_suffix("_ensures") {
            if exported
                || result != K::BooleanKeyword
                || params.is_empty()
                || contracts
                    .insert(format!("{scope}{owner}"), params.len() - 1)
                    .is_some()
            {
                return Err(format!("invalid namespace contract {scope}{name}").into());
            }
        } else {
            let qualified = format!("{scope}{name}");
            if result != K::BigIntKeyword
                || functions.insert(qualified.clone(), params.len()).is_some()
            {
                return Err(format!("invalid namespace implementation {qualified}").into());
            }
            names.push(qualified);
        }
    }
    if functions.is_empty() || functions != contracts {
        return Err("expected one matching _ensures in the same scope for every function".into());
    }
    Ok(names)
}

struct Evidence {
    term: String,
    detail: String,
}

fn assertion_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let &[helper, sample, actual, expected] = fields.as_slice() else {
        return Err("incomplete assertion observation".into());
    };
    let input = match sample {
        "emptyText" => "\"\"",
        "text" => "\"a\"",
        "zeroNumber" => "0",
        "number" => "1",
        "zeroBig" => "0n",
        "big" => "1n",
        "falsity" => "false",
        "truth" => "true",
        "symbol" => "Symbol()",
        "null" => "null",
        "undef" => "undefined",
        "object" => "{}",
        "fn" => "() => {}",
        _ => return Err("unexpected assertion sample".into()),
    };
    let detail = match (helper, actual, expected) {
        ("true", "true", "false") | ("true", "false", "true") => {
            format!("{name}: counterexample ({input}), returned {actual}, expected {expected}")
        }
        ("false", "true", "false") => {
            format!("{name}: counterexample ({input}), returned normally, assertion false")
        }
        _ => return Err("inconsistent assertion observation".into()),
    };
    Ok(Evidence {
        term: format!("⟨{helper}, .{sample}, {actual}, {expected}⟩"),
        detail,
    })
}

fn namespace_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let [returned, wanted, inputs @ ..] = fields.as_slice() else {
        return Err("incomplete namespace counterexample".into());
    };
    if !fields.iter().all(|s| integer(s)) || returned == wanted {
        return Err("invalid namespace counterexample".into());
    }
    let id: Vec<_> = name.chars().map(u32::from).collect();
    let args = inputs
        .iter()
        .map(|x| format!("{x}n"))
        .collect::<Vec<_>>()
        .join(", ");
    Ok(Evidence {
        term: format!(
            "⟨{id:?}, [{}], ({returned}), ({wanted})⟩",
            inputs.join(", ")
        ),
        detail: format!(
            "{name}: counterexample ({args}), returned {returned}n, expected {wanted}n"
        ),
    })
}

pub(super) fn verify(
    feature: Feature,
    work: &Path,
    mut code: String,
    functions: &[String],
) -> Result<effects::Report> {
    let ns = feature.scope();
    let (reader, inputs) = feature.reader();
    let prefix = feature.label();
    let (expression, observation) = match feature {
        Feature::Asserts => (
            "[toString o.inGuard, o.sample.label, toString o.actual, toString o.expected]",
            "Observation",
        ),
        Feature::Namespace | Feature::CommonJs | Feature::JsxContracts | Feature::Umd => (
            "[toString o.returned, toString o.wanted] ++ o.inputs.map toString",
            "Witness",
        ),
        _ => return Err("expected a group of contracts".into()),
    };
    let answers = Proposal {
        model: &code,
        work,
        feature,
    }
    .run(&format!(
        r#"  for result in {prefix}_file.verdicts do
    match result with
    | none => IO.println "proved"
    | some o => IO.println (String.intercalate " " ({expression}))"#
    ))?;
    if functions.is_empty() || answers.lines().count() != functions.len() {
        return Err("incomplete list of function verdicts".into());
    }
    let ids: Vec<_> = functions
        .iter()
        .map(|s| s.chars().map(u32::from).collect::<Vec<_>>())
        .collect();
    // Reduce the readers and all verdicts together. Each subsequent
    // theorem projects from that checked report instead of re-decoding
    // the complete source and JS for each function.
    let mut conclusions = String::new();
    let mut observations = Vec::with_capacity(functions.len());
    let mut audits = ["report", "read", "pair", "names", "results", "program"]
        .map(|s| format!("{prefix}_{s}"))
        .to_vec();
    let mut messages = Vec::with_capacity(functions.len());
    let mut first_bad = None;
    let mut failures = 0;
    for (i, (name, answer)) in functions.iter().zip(answers.lines()).enumerate() {
        if answer == "proved" {
            observations.push("none".to_owned());
            writeln!(
                conclusions,
                "
theorem {prefix}_result_{i} : {prefix}_file.verdicts[{i}]? = some none := by
  rw [{prefix}_results]
  rfl
theorem {prefix}_proved_{i} : {ns}.CorrectAt {inputs} {prefix}_file {i} :=
  {prefix}_pair.correctAt {prefix}_result_{i}"
            )?;
            audits.push(format!("{prefix}_result_{i}"));
            audits.push(format!("{prefix}_proved_{i}"));
            messages.push(format!("{name}: proved for all inputs"));
        } else {
            let bad = match feature {
                Feature::Asserts => assertion_witness(name, answer)?,
                Feature::Namespace | Feature::CommonJs | Feature::JsxContracts | Feature::Umd => {
                    namespace_witness(name, answer)?
                }
                _ => return Err("unexpected group verdict".into()),
            };
            writeln!(
                code,
                "def {prefix}_example_{i} : {ns}.{observation} := {}",
                bad.term
            )?;
            observations.push(format!("some {prefix}_example_{i}"));
            writeln!(conclusions, "
theorem {prefix}_witness_{i} : {prefix}_file.verdicts[{i}]? = some (some {prefix}_example_{i}) := by
  rw [{prefix}_results]
  rfl
theorem {prefix}_output_{i} : {ns}.CounterexampleAt {inputs} {prefix}_file {i} {prefix}_example_{i} :=
  {prefix}_pair.exposesAt {prefix}_witness_{i}
theorem {prefix}_refuted_{i} : ¬ {ns}.CorrectAt {inputs} {prefix}_file {i} :=
  {prefix}_pair.refutedAt {prefix}_witness_{i}")?;
            audits.extend(["witness", "output", "refuted"].map(|s| format!("{prefix}_{s}_{i}")));
            messages.push(bad.detail);
            failures += 1;
            first_bad.get_or_insert(i);
        }
    }
    let results = observations.join(", ");
    writeln!(
        code,
        "
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def {prefix}_summary (f : {ns}.File) := (f.names, f.verdicts)
theorem {prefix}_report : ({ns}.{reader} {inputs}).map {prefix}_summary =
    some ({ids:?}, [{results}]) := by rfl'
theorem {prefix}_read : ({ns}.{reader} {inputs}).isSome = true := by
  simpa using congrArg Option.isSome {prefix}_report
def {prefix}_file := ({ns}.{reader} {inputs}).get {prefix}_read
theorem {prefix}_pair : {ns}.Corresponds {inputs} {prefix}_file :=
  {ns}.{reader}_iff.mp (Option.some_get {prefix}_read).symm
theorem {prefix}_checked : {prefix}_summary {prefix}_file = ({ids:?}, [{results}]) := by
  have h := {prefix}_report
  rw [← Option.some_get {prefix}_read] at h
  exact Option.some.inj h
theorem {prefix}_names : {prefix}_file.names = {ids:?} :=
  congrArg Prod.fst {prefix}_checked
theorem {prefix}_results : {prefix}_file.verdicts = [{results}] :=
  congrArg Prod.snd {prefix}_checked
{conclusions}"
    )?;
    audits.push(format!("{prefix}_checked"));
    if let Some(i) = first_bad {
        writeln!(
            code,
            "
theorem {prefix}_program : ¬ {ns}.ProgramCorrect {inputs} :=
  {prefix}_pair.refutedProgram {prefix}_witness_{i}"
        )?;
    } else {
        writeln!(
            code,
            "
theorem {prefix}_program : {ns}.ProgramCorrect {inputs} :=
  {prefix}_pair.allProved (by rw [{prefix}_results]; rfl)"
        )?;
    }
    effects::certify(work, code, &audits, messages, failures)
}

#[test]
fn namespace_evidence_checks_every_integer() -> Result<()> {
    let bad = namespace_witness("A.f", "-1 0 0 1")?;
    assert_eq!(
        bad.detail,
        "A.f: counterexample (0n, 1n), returned -1n, expected 0n"
    );
    assert_eq!(bad.term, "⟨[65, 46, 102], [0, 1], (-1), (0)⟩");
    for answer in [
        "",
        "2",
        "4 4",
        "0 1 02",
        "-0 1",
        "2 x 0",
        "1 2 (3)",
        "1 2 0\n#eval",
    ] {
        assert!(namespace_witness("main", answer).is_err(), "{answer}");
    }
    Ok(())
}
