//! Contract groups whose individual verdicts can differ. Explicitly bind
//! the whole list of names before accepting even a single verdict.
use super::{effects, integer, program, Feature, Proposal, Result, K};
use std::{collections::BTreeMap, fmt::Write, path::Path};
use tsc_syntax::{NodeArena, NodeId};

pub(super) fn overload_names(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    if items.len() < 2 {
        return Err("expected overload declarations followed by their implementation".into());
    }
    let mut expected = None;
    let mut names = Vec::with_capacity(items.len());
    for (i, &id) in items.iter().enumerate() {
        let f = a
            .node(id)
            .as_function_declaration()
            .ok_or("expected overloads of one function")?;
        let name = program::ident(a, f.name)?;
        let implementation = i + 1 == items.len();
        if expected.is_some_and(|n| n != name)
            || !f.modifiers.is_some_and(|mods| {
                matches!(a.node_array(mods).nodes, [id]
                if a.node(*id).kind == K::ExportKeyword)
            })
            || f.asterisk_token.is_some()
            || f.type_parameters.is_some()
            || f.r#type.is_none()
            || f.body.is_some() != implementation
        {
            return Err("expected matching exported overloads and one typed implementation".into());
        }
        let [param] = a
            .node_array(f.parameters.ok_or("expected parameters")?)
            .nodes
        else {
            return Err("expected one required overload parameter".into());
        };
        let param = a
            .node(*param)
            .as_parameter()
            .ok_or("expected a parameter")?;
        if param.r#type.is_none()
            || param.dot_dot_dot_token.is_some()
            || param.initializer.is_some()
            || param.question_token.is_some()
            || param.modifiers.is_some()
        {
            return Err("expected a required typed overload parameter".into());
        }
        program::ident(a, param.name)?;
        expected = Some(name);
        names.push(if implementation {
            format!("{name}.implementation")
        } else {
            format!("{name}.{}", i + 1)
        });
    }
    Ok(names)
}

// A guard module consists entirely of exported type predicates. An
// assertion may have one private predicate before the public signature.
pub(super) fn predicate_names(
    a: &NodeArena,
    items: &[NodeId],
    asserts: bool,
) -> Result<Vec<String>> {
    if items.is_empty() || (asserts && items.len() > 2) {
        return Err("expected a predicate module or an assertion with an optional helper".into());
    }
    let mut names = Vec::with_capacity(items.len());
    for (i, &id) in items.iter().enumerate() {
        let assertion = asserts && i + 1 == items.len();
        let f = a
            .node(id)
            .as_function_declaration()
            .ok_or("expected a predicate declaration")?;
        let exported = f.modifiers.is_some_and(
            |mods| matches!(a.node_array(mods).nodes, [id] if a.node(*id).kind == K::ExportKeyword),
        );
        let predicate = f
            .r#type
            .and_then(|ty| a.node(ty).as_type_predicate())
            .ok_or("expected a type predicate or assertion signature")?;
        if f.body.is_none()
            || f.type_parameters.is_some()
            || f.asterisk_token.is_some()
            || (if asserts && !assertion {
                f.modifiers.is_some()
            } else {
                !exported
            })
            || predicate.asserts_modifier.is_some() != assertion
            || !assertion && predicate.r#type.is_none()
        {
            return Err("unexpected predicate signature or visibility".into());
        }
        let [arg] = a
            .node_array(f.parameters.ok_or("missing parameters")?)
            .nodes
        else {
            return Err("expected one predicate argument".into());
        };
        let arg = a.node(*arg).as_parameter().ok_or("expected a parameter")?;
        if arg.r#type.is_none()
            || arg.question_token.is_some()
            || arg.dot_dot_dot_token.is_some()
            || arg.initializer.is_some()
            || arg.modifiers.is_some()
            || program::ident(a, arg.name)? != program::ident(a, predicate.parameter_name)?
        {
            return Err("expected a predicate on the required typed parameter".into());
        }
        let name = program::ident(a, f.name)?.to_owned();
        if names.contains(&name) {
            return Err("duplicate predicate declaration".into());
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
    contracts(a, items, false)
}

// Aliases precede the functions. Only the sibling may supply types. Lean
// resolves qualified names and proves the exact tag of each annotation.
pub(super) fn import_names(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    let mut functions = items;
    while let Some((&id, rest)) = functions.split_first() {
        let Some(alias) = a.node(id).as_type_alias_declaration() else {
            break;
        };
        if alias.modifiers.is_some()
            || alias.type_parameters.is_some()
            || !alias
                .r#type
                .is_some_and(|ty| a.node(ty).kind == K::ImportType)
        {
            return Err("expected a private import type alias".into());
        }
        functions = rest;
    }
    if !functions
        .iter()
        .all(|&id| a.node(id).kind == K::FunctionDeclaration)
    {
        return Err("expected functions after import type aliases".into());
    }
    let mut imported = false;
    for id in items
        .iter()
        .flat_map(|&id| super::inspect::descendants(a, id))
    {
        let node = a.node(id);
        if node.kind == K::ImportKeyword {
            return Err("runtime imports are unsupported".into());
        }
        if let Some(ty) = node.as_import_type() {
            let specifier = ty
                .argument
                .and_then(|arg| a.node(arg).as_literal_type()?.literal)
                .and_then(|lit| a.node(lit).as_string_literal());
            if ty.is_type_of
                || ty.qualifier.is_none()
                || ty.type_arguments.is_some()
                || !specifier.is_some_and(|s| a.text(s.text) == b"./types.js")
            {
                return Err("expected a qualified import type from ./types.js".into());
            }
            imported = true;
        }
    }
    if !imported {
        return Err("missing import type".into());
    }
    contracts(a, functions, true)
}

fn contracts(a: &NodeArena, items: &[NodeId], imported: bool) -> Result<Vec<String>> {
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
                .is_some_and(|ty| imported || a.node(ty).kind == K::BigIntKeyword)
        }) {
            return Err(format!("unsupported namespace signature {scope}{name}").into());
        }
        if let Some(owner) = name.strip_suffix("_ensures") {
            if exported
                || (!imported && result != K::BooleanKeyword)
                || params.is_empty()
                || contracts
                    .insert(format!("{scope}{owner}"), params.len() - 1)
                    .is_some()
            {
                return Err(format!("invalid namespace contract {scope}{name}").into());
            }
        } else {
            let qualified = format!("{scope}{name}");
            if (!imported && result != K::BigIntKeyword)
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

// Keep every producer-controlled character out of Lean syntax. Witnesses
// are reconstructed entirely from validated naturals and Booleans.
fn printed_type(field: &str) -> Result<(Vec<u32>, String)> {
    let mut codes = Vec::new();
    let mut text = String::new();
    for token in field.split(',') {
        if !super::natural(token) {
            return Err("expected decimal type data".into());
        }
        let n: u8 = token.parse()?;
        if !(32..=126).contains(&n) {
            return Err("expected escaped ASCII type spelling".into());
        }
        codes.push(u32::from(n));
        text.push(char::from(n));
    }
    Ok((codes, text))
}

fn type_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let &[reverse @ ("true" | "false"), returned, wanted, offending, ref args @ ..] =
        fields.as_slice()
    else {
        return Err("incomplete type counterexample".into());
    };
    let (actual, actual_text) = printed_type(returned)?;
    let (expected, expected_text) = printed_type(wanted)?;
    let (part, part_text) = printed_type(offending)?;
    let mut inputs = Vec::new();
    let mut input_names = Vec::new();
    for arg in args {
        let (ns, text) = printed_type(arg)?;
        inputs.push(ns);
        input_names.push(text);
    }
    let instance = if inputs.is_empty() {
        String::new()
    } else {
        format!("<{}>", input_names.join(", "))
    };
    let target = if reverse == "true" {
        &actual_text
    } else {
        &expected_text
    };
    let id: Vec<_> = name.chars().map(u32::from).collect();
    Ok(Evidence {
        term: format!("⟨{id:?}, {inputs:?}, {actual:?}, {expected:?}, {reverse}, {part:?}⟩"),
        detail: format!("{name}{instance}: inferred {actual_text}, expected {expected_text}, {part_text} is not assignable to {target}"),
    })
}

#[derive(Clone, Copy)]
enum Existence {
    Input,
    Normal,
}

impl Existence {
    fn flags(self, line: &str, declarations: usize) -> Result<Vec<bool>> {
        let prefix = match self {
            Self::Input => "inputs ",
            Self::Normal => "normals ",
        };
        let flags = line
            .strip_prefix(prefix)
            .ok_or("missing domain report")?
            .split(' ')
            .map(str::parse::<bool>)
            .collect::<std::result::Result<Vec<_>, _>>()?;
        if flags.len() != declarations {
            return Err("incorrect domain count".into());
        }
        Ok(flags)
    }

    // Reduce the domain predicates together with the declaration verdicts.
    // Project a logical existence (or nonexistence) theorem for every index.
    fn certify(
        self,
        code: &mut String,
        audits: &mut Vec<String>,
        feature: Feature,
        flags: &[bool],
    ) -> Result<()> {
        let prefix = feature.label();
        let ns = feature.scope();
        let (tag, member, projection) = match self {
            Self::Normal => ("normal", "Normal", "row.2.2.2"),
            Self::Input if feature.assertions() => ("input", "Input", "row.2.2.1"),
            Self::Input => ("input", "Input", "row.2.2"),
        };
        writeln!(
            code,
            "theorem {prefix}_{tag}s : ({prefix}_file.functions.map fun (fn : {ns}.Function) => fn.has{member}) = {flags:?} :=
  congrArg (fun row => {projection}) {prefix}_checked"
        )?;
        audits.push(format!("{prefix}_{tag}s"));
        for (i, flag) in flags.iter().enumerate() {
            let (neg, term) = if *flag {
                ("", format!("fn.has{member}_iff.mp hit"))
            } else {
                ("¬ ", format!("by rw [← fn.has{member}_iff, hit]; decide"))
            };
            writeln!(
                code,
                "theorem {prefix}_{tag}_{i} :
    ∃ fn : {ns}.Function, {prefix}_file.functions[{i}]? = some fn ∧ {neg}fn.Has{member} := by
  have h : ({prefix}_file.functions.map fun (fn : {ns}.Function) => fn.has{member})[{i}]? = some {flag} := by
    rw [{prefix}_{tag}s]
    rfl
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨fn, slot, hit⟩ := h
  exact ⟨fn, slot, {term}⟩"
            )?;
            audits.push(format!("{prefix}_{tag}_{i}"));
        }
        Ok(())
    }
}

#[test]
fn every_input_flag_is_required() -> Result<()> {
    assert_eq!(
        Existence::Input.flags("inputs false true", 2)?,
        [false, true]
    );
    assert_eq!(
        Existence::Normal.flags("normals true false", 2)?,
        [true, false]
    );
    assert!(Existence::Normal.flags("inputs true false", 2).is_err());
    for line in [
        "",
        "normals false true",
        "counts false true",
        "inputs true",
        "inputs true 0",
        "inputs true  true",
        "inputs true false false",
    ] {
        assert!(Existence::Input.flags(line, 2).is_err(), "{line}");
    }
    Ok(())
}

fn type_counts(line: &str, declarations: usize) -> Result<Vec<usize>> {
    let mut values = Vec::new();
    for field in line
        .strip_prefix("counts ")
        .ok_or("missing type instantiation counts")?
        .split(' ')
    {
        if !super::natural(field) {
            return Err("malformed type instantiation count".into());
        }
        let n: usize = field.parse()?;
        if !n.is_power_of_two() || n > 1024 {
            return Err("invalid finite type argument domain".into());
        }
        values.push(n);
    }
    if values.len() != declarations {
        return Err("incorrect number of type argument domains".into());
    }
    Ok(values)
}

#[test]
fn type_evidence_contains_only_escaped_type_spellings() -> Result<()> {
    let w = type_witness("Id", "true 50 49,32,124,32,50 49 34,97,34")?;
    assert_eq!(
        w.term,
        "⟨[73, 100], [[34, 97, 34]], [50], [49, 32, 124, 32, 50], true, [49]⟩"
    );
    assert_eq!(
        w.detail,
        "Id<\"a\">: inferred 2, expected 1 | 2, 1 is not assignable to 2"
    );
    assert_eq!(type_counts("counts 1 32 1024", 3)?, [1, 32, 1024]);
    for bad in [
        "",
        "counts 4",
        "counts 0 4",
        "counts 1 01",
        "counts 1 2048",
        "counts 1 5",
    ] {
        assert!(type_counts(bad, 2).is_err(), "{bad}");
    }
    for bad in [
        "",
        "true 1",
        "false 50 51, 52",
        "false 50 51 52 #eval",
        "true 50 51 0",
        "false 50 -1 52",
    ] {
        assert!(type_witness("f", bad).is_err(), "{bad}");
    }
    Ok(())
}

fn sample_value(sample: &str) -> Result<&'static str> {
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
    Ok(input)
}

fn overload_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let [sample, result @ ..] = fields.as_slice() else {
        return Err("missing overload counterexample".into());
    };
    let input = sample_value(sample)?;
    let (term, returned) = return_value(input, result)?;
    Ok(Evidence {
        term: format!("⟨.{sample}, {term}⟩"),
        detail: format!("{name}: counterexample ({input}), returned {returned}, outside the declared result type"),
    })
}

fn return_value(input: &str, result: &[&str]) -> Result<(String, String)> {
    Ok(match result {
        ["argument"] => (".argument".into(), input.into()),
        ["zero"] => (".zero".into(), "0".into()),
        ["one"] => (".one".into(), "1".into()),
        ["null"] => (".null".into(), "null".into()),
        ["undef"] => (".undef".into(), "undefined".into()),
        ["bool", "0"] => (".bool false".into(), "false".into()),
        ["bool", "1"] => (".bool true".into(), "true".into()),
        ["big", n] if integer(n) => (format!(".big ({n})"), format!("{n}n")),
        ["text", len, values @ ..]
            if super::natural(len) && len.parse::<usize>()? == values.len() =>
        {
            let units = super::regexp::units(values.iter().copied())?;
            (
                format!(".text {units:?}"),
                crate::proof::samples::display_text(&units),
            )
        }
        _ => return Err("invalid result token".into()),
    })
}

fn variance_witness(name: &str, line: &str) -> Result<Evidence> {
    let mut tokens = line.split_ascii_whitespace();
    let (reverse, annotation, from, to) = match tokens.next() {
        Some("true") => (true, "in", "string | number", "string"),
        Some("false") => (false, "out", "string", "string | number"),
        _ => return Err("invalid variance direction".into()),
    };
    let mut parameter = Vec::new();
    let mut id = String::new();
    for t in tokens {
        let c: u8 = t.parse()?;
        if !super::natural(t)
            || !(c.is_ascii_alphabetic()
                || matches!(c, b'_' | b'$')
                || (!id.is_empty() && c.is_ascii_digit()))
        {
            return Err("invalid variance parameter".into());
        }
        parameter.push(c);
        id.push(c as char);
    }
    if id.is_empty() {
        return Err("missing variance parameter".into());
    }
    let key = name.chars().map(u32::from).collect::<Vec<_>>();
    Ok(Evidence {
        term: format!("⟨{key:?}, {parameter:?}, {reverse}⟩"),
        detail: format!("{name}: counterexample for {annotation} {id}, substitution {from} -> {to} violates assignability"),
    })
}

fn trial(sample: &str, second: &str, singleton: &str) -> Result<(&'static str, String)> {
    let first = sample_value(sample)?;
    let input = match (sample, second) {
        ("text", "true") => "\"b\"",
        ("zeroNumber", "true") => "-0",
        ("number", "true") => "-1",
        ("big", "true") => "-1n",
        ("object", "true") => "object#1",
        ("fn", "true") => "function#1",
        ("symbol", "true") => "symbol#1",
        _ => first,
    };
    let instance = match (singleton, sample) {
        ("true", "zeroNumber") => {
            // TypeScript's literal types collapse the two zeros. The modeled
            // refinement quantifies over sets of values using SameValue.
            format!("singleton({input}) (signed zeros are distinct in the Lean model)")
        }
        ("true", _) => format!("singleton({input})"),
        _ => "never".into(),
    };
    Ok((input, instance))
}

fn pair_witness(name: &str, answer: &str) -> Result<Evidence> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    let &[a, b, left @ ("true" | "false"), right @ ("true" | "false"), side @ ("left" | "right")] =
        fields.as_slice()
    else {
        return Err("expected both generic arguments, instantiations and selected input".into());
    };
    let (first, l) = trial(a, "false", left)?;
    let (second, r) = trial(b, "true", right)?;
    let value = if side == "left" { first } else { second };
    Ok(Evidence {
        term: format!("⟨.{a}, .{b}, {left}, {right}, .{side}⟩"),
        detail: format!("{name}: counterexample ({first}, {second}), type parameters = ({l}, {r}), returned {value}, outside the declared result type"),
    })
}

#[test]
fn pair_witness_distinguishes_payloads_and_preserves_selection() -> Result<()> {
    let w = pair_witness("choose", "text text true true right")?;
    assert_eq!(w.term, "⟨.text, .text, true, true, .right⟩");
    assert!(w.detail.contains(r#"returned "b""#));
    assert!(pair_witness("left", "big big false true left")?
        .detail
        .contains("returned 1n"));
    for invalid in [
        "",
        "text true true right",
        "big big true false center",
        "big big true no right",
        "text invalid false true left",
        "text text true true left extra",
    ] {
        assert!(pair_witness("bad", invalid).is_err(), "{invalid}");
    }
    Ok(())
}

fn generic_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let &[sample, second @ ("true" | "false"), singleton @ ("true" | "false"), ref result @ ..] =
        fields.as_slice()
    else {
        return Err("missing generic input or invalid instantiation".into());
    };
    let (input, instance) = trial(sample, second, singleton)?;
    let (term, returned) = return_value(input, result)?;
    Ok(Evidence {
        term: format!("⟨.{sample}, {second}, {singleton}, {term}⟩"),
        detail: format!("{name}: counterexample ({input}), type parameter = {instance}, returned {returned}, outside the declared result type"),
    })
}

#[test]
fn generic_evidence_keeps_the_instantiation_and_input() -> Result<()> {
    let alt = generic_witness("f", "text true true text 1 97")?;
    assert_eq!(alt.term, "⟨.text, true, true, .text [97]⟩");
    assert!(alt.detail.contains("singleton(\"b\")"));
    let signed = generic_witness("f", "zeroNumber true true zero")?;
    assert!(signed
        .detail
        .contains("singleton(-0) (signed zeros are distinct in the Lean model)"));
    assert!(signed.detail.contains("returned 0,"));
    assert_eq!(signed.term, "⟨.zeroNumber, true, true, .zero⟩");
    let empty = generic_witness("f", "undef false false argument")?;
    assert!(empty.detail.contains("never, returned undefined"));
    for bad in [
        "",
        "text 1 1 null",
        "unknown true true undef",
        "text true false text 1 65536",
        "text true true argument )",
        "big false true big -0",
        "big true true big 1 #eval",
    ] {
        assert!(generic_witness("f", bad).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
fn overload_evidence_checks_tags_arity_and_text() -> Result<()> {
    let w = overload_witness("f.1", "fn text 1 55296")?;
    assert_eq!(w.term, "⟨.fn, .text [55296]⟩");
    assert!(w.detail.contains("\"\\ud800\""));
    for bad in [
        "",
        "unknown null",
        "truth text 2 0",
        "big text 1 65536",
        "fn bool 2",
        "fn big -0",
        "fn null true",
        "text text 0 #eval",
        "big big 01",
        "text argument 1",
    ] {
        assert!(overload_witness("f.1", bad).is_err(), "{bad}");
    }
    Ok(())
}

fn guard_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let &[sample, actual, expected] = fields.as_slice() else {
        return Err("incomplete predicate observation".into());
    };
    if !matches!((actual, expected), ("true", "false") | ("false", "true")) {
        return Err("expected a Boolean mismatch".into());
    }
    let (input, tag) = match sample {
        "nan" => ("NaN", ".nan".to_owned()),
        "negZero" => ("-0", ".negZero".to_owned()),
        "infinity" => ("Infinity", ".infinity".to_owned()),
        other => (sample_value(other)?, format!(".basic .{other}")),
    };
    Ok(Evidence {
        term: format!("⟨{tag}, {actual}, {expected}⟩"),
        detail: format!("{name}: counterexample ({input}), returned {actual}, expected {expected}"),
    })
}

#[test]
fn guard_witness_checks_both_directions_and_class_names() -> Result<()> {
    assert_eq!(
        guard_witness("p", "negZero false true")?.term,
        "⟨.negZero, false, true⟩"
    );
    assert_eq!(
        guard_witness("p", "null true false")?.term,
        "⟨.basic .null, true, false⟩"
    );
    for invalid in [
        "",
        "nan false",
        "NaN true false",
        "zero true false",
        "fn false false",
        "negZero true false extra",
        "undef true 0",
        "null true false #eval",
    ] {
        assert!(guard_witness("p", invalid).is_err());
    }
    Ok(())
}

fn assertion_witness(name: &str, line: &str) -> Result<Evidence> {
    let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
    let &[helper, sample, actual, expected] = fields.as_slice() else {
        return Err("incomplete assertion observation".into());
    };
    let input = sample_value(sample)?;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MachineCase {
    Proved,
    Opaque,
    Replay(&'static str),
}

// The mixed reader carries the witness constructor in each answer.
// Only validated constructors and primitive literals enter the certificate.
fn generic_failure(feature: Feature, name: &str, answer: &str) -> Result<(Evidence, MachineCase)> {
    let (tag, arity, payload, replay) = match feature {
        Feature::Generic
        | Feature::GenericType
        | Feature::GenericCall
        | Feature::GenericCallType => ("", 1, answer, "⟨_, rfl⟩"),
        Feature::GenericPair | Feature::GenericPairType => ("", 2, answer, "⟨_, rfl⟩ ⟨_, rfl⟩"),
        Feature::GenericModule | Feature::GenericModuleType => match answer.split_once(' ') {
            Some(("unary", value)) => (".unary ", 1, value, "⟨[_], rfl⟩"),
            Some(("pair", value)) => (".pair ", 2, value, "⟨[_, _], rfl⟩"),
            _ => return Err("missing unary or pair generic witness".into()),
        },
        _ => return Err("expected a generic declaration".into()),
    };
    let mut bad = if arity == 1 {
        generic_witness(name, payload)?
    } else {
        pair_witness(name, payload)?
    };
    bad.term.insert_str(0, tag);
    // Opaque object and callable identities have no scalar machine input.
    let opaque = payload
        .split_ascii_whitespace()
        .take(arity)
        .any(|s| matches!(s, "object" | "fn"));
    Ok((
        bad,
        if opaque {
            MachineCase::Opaque
        } else {
            MachineCase::Replay(replay)
        },
    ))
}

#[test]
fn mixed_generic_witness_chooses_the_exact_constructor_and_all_inputs() -> Result<()> {
    let f = Feature::GenericModule;
    let (unary, replay) = generic_failure(f, "overwrite", "unary zeroBig false true big 1")?;
    assert_eq!(unary.term, ".unary ⟨.zeroBig, false, true, .big (1)⟩");
    assert_eq!(replay, MachineCase::Replay("⟨[_], rfl⟩"));
    let (pair, replay) = generic_failure(f, "swapped", "pair text text true true right")?;
    assert_eq!(pair.term, ".pair ⟨.text, .text, true, true, .right⟩");
    assert_eq!(replay, MachineCase::Replay("⟨[_, _], rfl⟩"));
    for answer in [
        "unary object false true null",
        "pair text fn true true right",
        "pair object text true true left",
    ] {
        assert_eq!(generic_failure(f, "bad", answer)?.1, MachineCase::Opaque);
    }
    for answer in [
        "text text true true right",
        "pair text true true null",
        "unary text text true true right",
        "pair text text true true right #eval",
        "unary zeroBig false true big 1 )",
    ] {
        assert!(generic_failure(f, "bad", answer).is_err(), "{answer}");
    }
    Ok(())
}

fn generic_execution(
    code: &mut String,
    audits: &mut Vec<String>,
    feature: Feature,
    cases: &[MachineCase],
    first_bad: Option<usize>,
) -> Result<()> {
    let ns = feature.scope();
    let m = format!("{ns}.Machine");
    let prefix = feature.label();
    let (neg, typed, proof) = if let Some(i) = first_bad {
        (
            "¬ ",
            format!("{prefix}_pair.parsed.refutedProgram {prefix}_witness_{i}"),
            format!("fun cert => {prefix}_program cert.correct"),
        )
    } else {
        // The call reader keeps its original declarations alongside the
        // expanded functions used by File.verify.
        let unfold = if feature == Feature::GenericCall {
            format!("change {prefix}_file.verdicts.all Option.isNone = true")
        } else {
            format!("unfold {ns}.File.verify")
        };
        ("", format!("{prefix}_program.typed"),
            format!("⟨{prefix}_file, {prefix}_machine, {prefix}_link, {prefix}_file.verify_iff.mp (by {unfold}; rw [{prefix}_results]; rfl)⟩"))
    };
    writeln!(
        code,
        "theorem {prefix}_agrees : {ns}.Agrees sourceText emittedText :=
  {prefix}_pair.agrees
theorem {prefix}_typed : {neg}{ns}.TypeCorrect sourceText :=
  {typed}
theorem {prefix}_connected : ({m}.attach {prefix}_file.scripts emittedText).isSome = true := by rfl'
def {prefix}_machine := ({m}.attach {prefix}_file.scripts emittedText).get {prefix}_connected
theorem {prefix}_link : {m}.Attached sourceText emittedText {prefix}_file {prefix}_machine :=
  ({m}.attached_iff {prefix}_pair).mp (Option.some_get {prefix}_connected).symm
theorem {prefix}_pure : ECMA.Purity.Certified {prefix}_machine :=
  {prefix}_link.bridge.certified
theorem {prefix}_correct : {neg}{m}.Certified sourceText emittedText :=
  {proof}"
    )?;
    audits.extend(
        ["agrees", "typed", "connected", "link", "pure", "correct"]
            .map(|s| format!("{prefix}_{s}")),
    );
    for (i, case) in cases.iter().enumerate() {
        match case {
            MachineCase::Proved => writeln!(code,
                "theorem {prefix}_execution_{i} : {m}.SatisfiesAt sourceText emittedText {prefix}_file {prefix}_machine {i} :=
  {prefix}_link.satisfiesAt {prefix}_result_{i}")?,
            MachineCase::Replay(inputs) => {
                if feature == Feature::GenericCall {
                    writeln!(code,
                        "theorem {prefix}_machine_trace_{i} : {m}.TracedReplayAt sourceText emittedText {prefix}_file {prefix}_machine {i} {prefix}_example_{i} :=
  {prefix}_link.traceReplaysAt {prefix}_witness_{i} {inputs}
theorem {prefix}_execution_{i} : {m}.ReplaysAt sourceText emittedText {prefix}_file {prefix}_machine {i} {prefix}_example_{i} :=
  {prefix}_machine_trace_{i}.1")?;
                    audits.push(format!("{prefix}_machine_trace_{i}"));
                } else {
                    writeln!(code,
                        "theorem {prefix}_execution_{i} : {m}.ReplaysAt sourceText emittedText {prefix}_file {prefix}_machine {i} {prefix}_example_{i} :=
  {prefix}_link.replaysAt {prefix}_witness_{i} {inputs}")?;
                }
            }
            MachineCase::Opaque => continue,
        }
        audits.push(format!("{prefix}_execution_{i}"));
    }
    Ok(())
}

#[test]
fn generic_execution_binds_traces_without_renumbering_opaque_inputs() -> Result<()> {
    let mut code = String::new();
    let mut audits = Vec::new();
    generic_execution(
        &mut code,
        &mut audits,
        Feature::GenericCall,
        &[
            MachineCase::Opaque,
            MachineCase::Replay("⟨_, rfl⟩"),
            MachineCase::Proved,
        ],
        Some(0),
    )?;
    assert!(!code.contains("generic_call_execution_0"));
    assert!(code.contains("generic_call_link.traceReplaysAt generic_call_witness_1"));
    for name in [
        "generic_call_machine_trace_1",
        "generic_call_execution_1",
        "generic_call_execution_2",
    ] {
        assert!(audits.iter().any(|item| item == name), "{name}");
    }
    Ok(())
}

pub(super) fn verify(
    feature: Feature,
    work: &Path,
    mut code: String,
    functions: &[String],
    rejected: &[String],
) -> Result<effects::Report> {
    let ns = feature.scope();
    let (reader, inputs) = feature.reader();
    let prefix = feature.label();
    let (relation, program, correct, counterexample) = if feature.source_function() {
        (
            "Parsed",
            "TypeCorrect",
            "TypeCorrectAt",
            "TypeCounterexampleAt",
        )
    } else {
        (
            "Corresponds",
            "ProgramCorrect",
            "CorrectAt",
            "CounterexampleAt",
        )
    };
    let (expression, observation) = match feature {
        Feature::Variance => ("[toString o.reverse] ++ o.parameter.map toString", "Witness"),
        Feature::TypeLevel => (
            "[toString o.reverse, pack o.returned, pack o.wanted, pack o.offending] ++ o.inputs.map pack",
            "Witness",
        ),
        Feature::GenericPair | Feature::GenericPairType => (
            r#"[o.left.label, o.right.label, toString o.leftSingleton, toString o.rightSingleton, if o.returned = ECMA.GenericPairs.Side.left then "left" else "right"]"#,
            "Witness",
        ),
        Feature::GenericModule | Feature::GenericModuleType => (
            r#"match (o : ECMA.GenericModules.Witness) with
        | .unary w => ["unary", w.input.label, toString w.second, toString w.singleton, w.returned.tokens]
        | .pair w => ["pair", w.left.label, w.right.label, toString w.leftSingleton, toString w.rightSingleton,
          if w.returned = ECMA.GenericPairs.Side.left then "left" else "right"]"#,
            "Witness",
        ),
        Feature::Generic | Feature::GenericType | Feature::GenericCall | Feature::GenericCallType => (
            "[o.input.label, toString o.second, toString o.singleton, o.returned.tokens]",
            "Witness",
        ),
        Feature::Overload | Feature::OverloadType => ("[o.input.label, o.returned.tokens]", "Witness"),
        Feature::TypeGuards => ("[o.sample.label, toString o.actual, toString o.expected]", "Witness"),
        Feature::Asserts | Feature::AssertsType => (
            "[toString o.inGuard, o.sample.label, toString o.actual, toString o.expected]",
            "Observation",
        ),
        Feature::Namespace
        | Feature::CommonJs
        | Feature::CommonJsProject
        | Feature::NamespaceProject
        | Feature::JsxContracts
        | Feature::With
        | Feature::ImportTypes
        | Feature::Umd => (
            "[toString o.returned, toString o.wanted] ++ o.inputs.map toString",
            "Witness",
        ),
        _ => return Err("expected a group of contracts".into()),
    };
    let check_inputs = feature.generic() || feature.predicate();
    let mut setup = if feature == Feature::TypeLevel {
        format!(
            r#"  let pack := fun (xs : List Nat) => String.intercalate "," (xs.map toString)
  IO.println ("counts " ++ String.intercalate " " ({prefix}_file.counts.map toString))
"#
        )
    } else if check_inputs {
        format!(
            r#"  IO.println ("inputs " ++ String.intercalate " " ({prefix}_file.functions.map fun (fn : {ns}.Function) => toString fn.hasInput))
"#
        )
    } else {
        String::new()
    };
    if feature.assertions() {
        writeln!(
            setup,
            r#"  IO.println ("normals " ++ String.intercalate " " ({prefix}_file.functions.map fun (fn : {ns}.Function) => toString fn.hasNormal))"#
        )?;
    }
    let answers = Proposal {
        model: &code,
        work,
        feature,
    }
    .run(&format!(
        r#"{setup}  for result in {prefix}_file.verdicts do
    match result with
    | none => IO.println "proved"
    | some o => IO.println (String.intercalate " " ({expression}))"#
    ))?;
    let mut lines = answers.lines();
    let counts = if feature == Feature::TypeLevel {
        Some(type_counts(
            lines.next().ok_or("missing type report")?,
            functions.len(),
        )?)
    } else {
        None
    };
    let domains = if check_inputs {
        Some(Existence::Input.flags(
            lines.next().ok_or("missing input domains")?,
            functions.len(),
        )?)
    } else {
        None
    };
    let normals = if feature.assertions() {
        let values = Existence::Normal.flags(
            lines.next().ok_or("missing normal returns")?,
            functions.len(),
        )?;
        let inputs = domains.as_ref().ok_or("missing assertion input domains")?;
        if values
            .iter()
            .zip(inputs)
            .any(|(&normal, &input)| normal && !input)
        {
            return Err("normal return reported for an empty input domain".into());
        }
        Some(values)
    } else {
        None
    };
    if functions.is_empty() || lines.clone().count() != functions.len() {
        return Err("incomplete list of function verdicts".into());
    }
    if feature == Feature::Variance {
        let mut refuted = functions
            .iter()
            .zip(lines.clone())
            .filter(|(_, a)| *a != "proved")
            .map(|(name, _)| name)
            .collect::<Vec<_>>();
        refuted.sort_unstable();
        if !refuted.into_iter().eq(rejected) {
            return Err("compiler and Lean disagree on rejected variance declarations".into());
        }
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
    let mut machine = Vec::new();
    let runtime = feature.generic() && !feature.type_only();
    let mut first_bad = None;
    let mut failures = 0;
    for (i, (name, answer)) in functions.iter().zip(lines).enumerate() {
        let inhabited = domains.as_ref().map(|flags| flags[i]);
        let returns = normals.as_ref().map(|flags| flags[i]);
        if answer == "proved" {
            if runtime {
                machine.push(MachineCase::Proved);
            }
            observations.push("none".to_owned());
            writeln!(
                conclusions,
                "
theorem {prefix}_result_{i} : {prefix}_file.verdicts[{i}]? = some none := by
  rw [{prefix}_results]
  rfl
theorem {prefix}_proved_{i} : {ns}.{correct} {inputs} {prefix}_file {i} :=
  {prefix}_pair.correctAt {prefix}_result_{i}"
            )?;
            audits.push(format!("{prefix}_result_{i}"));
            audits.push(format!("{prefix}_proved_{i}"));
            let result = match inhabited {
                Some(false) => "proved vacuously (no input in the modeled domain)",
                Some(true) if returns == Some(false) => {
                    "proved vacuously (no normal return on the modeled domain)"
                }
                Some(true) if feature.assertions() && i + 1 == functions.len() => {
                    "proved on every normal return"
                }
                Some(true) if feature.predicate() => {
                    "proved in both directions on every modeled input"
                }
                Some(true) => "proved for all inputs in the modeled domains",
                None => "proved for all inputs",
            };
            messages.push(format!("{name}: {result}"));
        } else {
            if inhabited == Some(false) || returns == Some(false) {
                return Err("counterexample requires an admitted input and a normal return".into());
            }
            let bad = match feature {
                Feature::Variance => variance_witness(name, answer)?,
                Feature::TypeLevel => type_witness(name, answer)?,
                _ if feature.generic() => {
                    let (bad, case) = generic_failure(feature, name, answer)?;
                    if runtime {
                        machine.push(case);
                    }
                    bad
                }
                Feature::Overload | Feature::OverloadType => overload_witness(name, answer)?,
                Feature::TypeGuards => guard_witness(name, answer)?,
                Feature::Asserts | Feature::AssertsType => assertion_witness(name, answer)?,
                Feature::Namespace
                | Feature::CommonJs
                | Feature::CommonJsProject
                | Feature::NamespaceProject
                | Feature::JsxContracts
                | Feature::With
                | Feature::ImportTypes
                | Feature::Umd => namespace_witness(name, answer)?,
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
theorem {prefix}_output_{i} : {ns}.{counterexample} {inputs} {prefix}_file {i} {prefix}_example_{i} :=
  {prefix}_pair.exposesAt {prefix}_witness_{i}
theorem {prefix}_refuted_{i} : ¬ {ns}.{correct} {inputs} {prefix}_file {i} :=
  {prefix}_pair.refutedAt {prefix}_witness_{i}")?;
            audits.extend(["witness", "output", "refuted"].map(|s| format!("{prefix}_{s}_{i}")));
            if matches!(feature, Feature::GenericCall | Feature::GenericCallType) {
                let trace = if feature.type_only() {
                    "SourceTraceAt"
                } else {
                    "PairedTraceAt"
                };
                writeln!(
                    conclusions,
                    "theorem {prefix}_trace_{i} : {ns}.{trace} {inputs} {prefix}_file {i}
    {prefix}_example_{i}.value ({prefix}_example_{i}.returned.value {prefix}_example_{i}.value) :=
  {prefix}_output_{i}.traced"
                )?;
                audits.push(format!("{prefix}_trace_{i}"));
            }
            messages.push(bad.detail);
            failures += 1;
            first_bad.get_or_insert(i);
        }
    }
    let results = observations.join(", ");
    let (more, data, second) = if let Some(values) = &counts {
        (
            String::from(", f.counts"),
            format!(", {values:?}"),
            "(fun row => row.2.1)",
        )
    } else if let (Some(flags), Some(normal)) = (&domains, &normals) {
        (
            format!(", f.functions.map (fun (fn : {ns}.Function) => fn.hasInput), f.functions.map (fun (fn : {ns}.Function) => fn.hasNormal)"),
            format!(", {flags:?}, {normal:?}"),
            "(fun row => row.2.1)",
        )
    } else if let Some(flags) = &domains {
        (
            format!(", f.functions.map (fun (fn : {ns}.Function) => fn.hasInput)"),
            format!(", {flags:?}"),
            "(fun row => row.2.1)",
        )
    } else {
        (String::new(), String::new(), "Prod.snd")
    };
    // Normalizing a complete type-level report traverses nested conditional
    // types and every inferred tuple or object in one kernel equality.
    let depth = if feature == Feature::TypeLevel {
        96000
    } else {
        32000
    };
    writeln!(
        code,
        "
set_option maxRecDepth {depth}
set_option maxHeartbeats 12000000

def {prefix}_summary (f : {ns}.File) := (f.names, f.verdicts{more})
theorem {prefix}_report : ({ns}.{reader} {inputs}).map {prefix}_summary =
    some ({ids:?}, [{results}]{data}) := by rfl'
theorem {prefix}_read : ({ns}.{reader} {inputs}).isSome = true := by
  simpa using congrArg Option.isSome {prefix}_report
def {prefix}_file := ({ns}.{reader} {inputs}).get {prefix}_read
theorem {prefix}_pair : {ns}.{relation} {inputs} {prefix}_file :=
  {ns}.{reader}_iff.mp (Option.some_get {prefix}_read).symm
theorem {prefix}_checked : {prefix}_summary {prefix}_file = ({ids:?}, [{results}]{data}) := by
  have h := {prefix}_report
  rw [← Option.some_get {prefix}_read] at h
  exact Option.some.inj h
theorem {prefix}_names : {prefix}_file.names = {ids:?} :=
  congrArg Prod.fst {prefix}_checked
theorem {prefix}_results : {prefix}_file.verdicts = [{results}] :=
  congrArg {second} {prefix}_checked
{conclusions}"
    )?;
    audits.push(format!("{prefix}_checked"));
    if let Some(i) = first_bad {
        writeln!(
            code,
            "
theorem {prefix}_program : ¬ {ns}.{program} {inputs} :=
  {prefix}_pair.refutedProgram {prefix}_witness_{i}"
        )?;
    } else {
        writeln!(
            code,
            "
theorem {prefix}_program : {ns}.{program} {inputs} :=
  {prefix}_pair.allProved (by rw [{prefix}_results]; rfl)"
        )?;
    }
    if feature == Feature::OverloadType {
        writeln!(
            code,
            "theorem {prefix}_inventory : {ns}.Inventory {prefix}_file := {prefix}_pair.inventory"
        )?;
        audits.push(format!("{prefix}_inventory"));
    }
    if let Some(values) = &counts {
        writeln!(
            code,
            "theorem {prefix}_instances : {prefix}_file.counts = {values:?} :=
  congrArg (fun row => row.2.2) {prefix}_checked
theorem {prefix}_coverage :
    ∃ jobs, {ns}.jobs sourceText = some jobs ∧
      {prefix}_file.names = jobs.map {ns}.Job.name ∧
      {prefix}_file.counts = jobs.map (fun j => 2 ^ j.domains.flatten.length) ∧
      {prefix}_file.verdicts.length = jobs.length :=
  {prefix}_pair.coverage"
        )?;
        audits.extend(["instances", "coverage"].map(|s| format!("{prefix}_{s}")));
    }
    if let Some(flags) = &domains {
        Existence::Input.certify(&mut code, &mut audits, feature, flags)?;
    }
    if let Some(flags) = &normals {
        Existence::Normal.certify(&mut code, &mut audits, feature, flags)?;
    }
    if runtime {
        generic_execution(&mut code, &mut audits, feature, &machine, first_bad)?;
    }
    if feature == Feature::ImportTypes {
        writeln!(
            code,
            "open {ns} in
theorem {prefix}_linked : Linked {prefix}_file.declaration {prefix}_file.source :=
  {prefix}_pair.linked
open {ns} in
theorem {prefix}_origin :
    ∃ d ∈ {prefix}_file.source.functions, ∃ r ty, r.Binds {prefix}_file.declaration ty ∧
      ((d.result.Mentions {prefix}_file.source.aliases r ∧ Exact d.output ty) ∨
        ∃ p ∈ d.params, p.annotation.Mentions {prefix}_file.source.aliases r ∧ Exact .big ty) :=
  {prefix}_linked.imported
open {ns} in
theorem {prefix}_erased :
    (Reader.source sourceText).map SourceFile.table = Reader.emitted emittedText ∧
    ∀ e ∈ {prefix}_file.table, ∃ d ∈ {prefix}_file.source.functions, d.entry = e ∧
      d.Typed {prefix}_file.declaration {prefix}_file.source.aliases :=
  {prefix}_pair.erased"
        )?;
        audits.extend(["linked", "origin", "erased"].map(|s| format!("{prefix}_{s}")));
    }
    if feature == Feature::JsxContracts {
        writeln!(
            code,
            "theorem {prefix}_order (x : Int) :
    ({ns}.readTS sourceText).map (fun p => p.renderer.events ECMA.JSX.attributes x) =
    ({ns}.readJS emittedText).map (fun p => p.renderer.events ECMA.JSX.properties x) :=
  {prefix}_pair.order x"
        )?;
        audits.push(format!("{prefix}_order"));
    }
    if feature == Feature::NamespaceProject {
        writeln!(
            code,
            "theorem {prefix}_sources : {ns}.Inventory sourceText emittedText {prefix}_file :=
  {prefix}_pair.inventory
theorem {prefix}_imports : {ns}.Resolved sourceText emittedText {prefix}_file :=
  {prefix}_pair.resolved
theorem {prefix}_shared : {ns}.Shared {prefix}_file :=
  {prefix}_pair.identities
theorem {prefix}_calls {{path : List ECMA.Ident}} {{xs : List Int}} {{out : Int}}
    (call : {prefix}_file.invoke path xs = some out) :
    {ns}.Direct.Observed {prefix}_file.modules path xs out :=
  {ns}.Direct.invoked {prefix}_pair call"
        )?;
        audits.extend(["sources", "imports", "shared", "calls"].map(|s| format!("{prefix}_{s}")));
    }
    if feature.contract_project() {
        // Retain module-local bodies and resolve every call on the original
        // graph, including the body and postcondition of a failed contract.
        let field = if feature == Feature::NamespaceProject {
            "modules"
        } else {
            "chunks"
        };
        let graph = format!("{prefix}_file.{field}");
        let (neg, proof) = if first_bad.is_some() {
            (
                "¬ ",
                format!("fun h => {prefix}_program (({ns}.Direct.program {prefix}_pair).mpr h)"),
            )
        } else {
            (
                "",
                format!("({ns}.Direct.program {prefix}_pair).mp {prefix}_program"),
            )
        };
        writeln!(
            code,
            "theorem {prefix}_direct : {neg}{ns}.Direct.Correct {graph} := {proof}"
        )?;
        audits.push(format!("{prefix}_direct"));
        for (i, evidence) in observations.iter().enumerate() {
            let (lemma, origin, claim) = if evidence == "none" {
                (
                    "approved",
                    "proved",
                    format!(
                        "{prefix}_file.names[{i}]? = some (m.key ++ [46] ++ e.qualified) ∧
      {ns}.Direct.Fulfills {graph} m e"
                    ),
                )
            } else {
                (
                    "refuted",
                    "output",
                    format!(
                        "{prefix}_file.names[{i}]? = some {prefix}_example_{i}.name ∧
      {ns}.Direct.Replays {graph} m e {prefix}_example_{i} ∧
      ¬ {ns}.Direct.Fulfills {graph} m e"
                    ),
                )
            };
            writeln!(
                code,
                "theorem {prefix}_original_{i} :
    ∃ m e, ({ns}.Direct.bodies {graph})[{i}]? = some (m,e) ∧
      {claim} :=
  {ns}.Direct.{lemma} {prefix}_{origin}_{i}"
            )?;
            audits.push(format!("{prefix}_original_{i}"));
        }
    }
    let mut report = effects::certify(work, code, &audits, messages, failures)?;
    report.type_instances = counts;
    if feature.predicate() {
        report.predicate_inputs = domains;
        report.normal_returns = normals;
    } else {
        report.generic_inputs = domains;
    }
    Ok(report)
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

#[test]
fn variance_parameters_are_encoded_as_character_codes() -> Result<()> {
    let example = variance_witness("Sink", "true 84 95 49")?;
    assert_eq!(example.term, "⟨[83, 105, 110, 107], [84, 95, 49], true⟩");
    for invalid in [
        "",
        "false",
        "0 84",
        "true 49",
        "true 090",
        "true -1",
        "true 84 93",
        "true T",
        "false 10000",
    ] {
        assert!(variance_witness("Bad", invalid).is_err(), "{invalid}");
    }
    Ok(())
}
