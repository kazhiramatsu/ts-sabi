//! Source-only proof entry points. TypeScript provides the declaration
//! inventory and strict diagnostics. Lean rereads that exact snapshot
//! and must account for all the names in order. No JS output is needed.
use super::{effects, encode_text, group, library, program, Feature, Model, Result, K};
use std::{fs, path::Path, process::Command};
use tsc_syntax::{NodeArena, NodeId};

pub(super) fn aliases(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    let mut helpers = std::collections::BTreeSet::new();
    let mut names = Vec::new();
    for &id in items {
        let alias = a
            .node(id)
            .as_type_alias_declaration()
            .ok_or("expected only type aliases")?;
        let name = program::ident(a, alias.name)?;
        let claim = if let Some(suffix) = name.strip_prefix("check_") {
            if suffix.is_empty()
                || name.ends_with("_ensures")
                || alias
                    .r#type
                    .and_then(|t| a.node(t).as_tuple_type())
                    .and_then(|tuple| tuple.elements)
                    .is_none_or(|elements| a.node_array(elements).nodes.len() != 2)
            {
                return Err(
                    format!("{name}: expected type check_name = [Actual, Expected]").into(),
                );
            }
            name
        } else if let Some(target) = name.strip_suffix("_ensures") {
            if !helpers.contains(target) {
                return Err(format!("{name}: expected a preceding type alias {target}").into());
            }
            target
        } else {
            if !helpers.insert(name) {
                return Err(format!("duplicate type alias {name}").into());
            }
            continue;
        };
        if names.iter().any(|n| n == claim) {
            return Err(format!("duplicate specification for {claim}").into());
        }
        names.push(claim.to_owned());
    }
    if names.is_empty() {
        return Err("expected at least one check_name or Name_ensures type specification".into());
    }
    Ok(names)
}

pub(super) fn generics(a: &NodeArena, items: &[NodeId], arity: usize) -> Result<Vec<String>> {
    let mut names = Vec::with_capacity(items.len());
    for &id in items {
        let f = a
            .node(id)
            .as_function_declaration()
            .ok_or("expected only generic function declarations")?;
        let name = program::ident(a, f.name)?;
        if !f.modifiers.is_some_and(
            |mods| matches!(a.node_array(mods).nodes, [id] if a.node(*id).kind == K::ExportKeyword),
        ) || f.asterisk_token.is_some()
            || f.r#type.is_none()
            || f.body.is_none()
            || names.iter().any(|n| n == name)
        {
            return Err(format!(
                "{name}: expected a distinct exported function with a result type"
            )
            .into());
        }
        let types = a
            .node_array(f.type_parameters.ok_or("expected type parameters")?)
            .nodes;
        let params = a
            .node_array(f.parameters.ok_or("missing parameters")?)
            .nodes;
        if types.len() != arity || params.len() != arity {
            return Err(
                format!("{name}: expected {arity} type parameters and {arity} arguments").into(),
            );
        }
        let mut type_names = std::collections::BTreeSet::new();
        let mut value_names = std::collections::BTreeSet::new();
        for (&ty, &arg) in types.iter().zip(params) {
            let ty = a
                .node(ty)
                .as_type_parameter()
                .ok_or("missing type parameter")?;
            let arg = a.node(arg).as_parameter().ok_or("expected a parameter")?;
            if !type_names.insert(program::ident(a, ty.name)?)
                || !value_names.insert(program::ident(a, arg.name)?)
                || ty.modifiers.is_some()
                || ty.r#default.is_some()
                || ty.expression.is_some()
                || arg.r#type.is_none()
                || arg.dot_dot_dot_token.is_some()
                || arg.initializer.is_some()
                || arg.question_token.is_some()
                || arg.modifiers.is_some()
            {
                return Err(format!("{name}: unsupported generic signature").into());
            }
        }
        names.push(name.to_owned());
    }
    if names.is_empty() {
        return Err("expected at least one generic function".into());
    }
    Ok(names)
}

pub(super) fn variance(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    let mut names = Vec::new();
    for &id in items {
        let node = a.node(id);
        let (id, params) = if let Some(d) = node.as_type_alias_declaration() {
            (d.name, d.type_parameters)
        } else if let Some(d) = node.as_interface_declaration() {
            (d.name, d.type_parameters)
        } else {
            return Err("expected an annotated type alias or interface".into());
        };
        let name = program::ident(a, id)?;
        let mut annotated = false;
        for &id in a
            .node_array(params.ok_or("missing variance parameters")?)
            .nodes
        {
            let p = a
                .node(id)
                .as_type_parameter()
                .ok_or("invalid type parameter")?;
            program::ident(a, p.name)?;
            if p.constraint.is_some() || p.r#default.is_some() || p.expression.is_some() {
                return Err(format!("{name}: unsupported variance parameter").into());
            }
            if let Some(ms) = p.modifiers {
                let modifiers = a.node_array(ms).nodes;
                if !matches!(modifiers, [id] if matches!(a.node(*id).kind, K::InKeyword | K::OutKeyword))
                    && !matches!(modifiers, [i, o] if a.node(*i).kind == K::InKeyword && a.node(*o).kind == K::OutKeyword)
                {
                    return Err(format!("{name}: invalid variance annotation").into());
                }
                annotated = true;
            }
        }
        if !annotated || names.iter().any(|n| n == name) {
            return Err(format!(
                "{name}: expected a distinct declaration with an in or out annotation"
            )
            .into());
        }
        names.push(name.to_owned());
    }
    if names.is_empty() {
        return Err("expected at least one variance annotation".into());
    }
    Ok(names)
}

// A failed variance contract is itself a strict compiler error. Permit
// precisely this diagnostic family on the isolated input. The names must
// agree with the declarations independently refuted by Lean.
fn variance_diagnostics(bytes: &[u8]) -> Option<Vec<String>> {
    let mut names = std::collections::BTreeSet::new();
    for line in std::str::from_utf8(bytes).ok()?.lines() {
        if !names.is_empty() && line.starts_with("  ") && !line.contains("error TS") {
            continue;
        }
        let (loc, rest) = line
            .strip_prefix("input.ts(")?
            .split_once("): error TS2636: Type '")?;
        let (row, col) = loc.split_once(',')?;
        if [row, col].iter().any(|x| {
            !x.bytes().all(|b| b.is_ascii_digit()) || x.parse::<usize>().map_or(true, |v| v == 0)
        }) {
            return None;
        }
        let (name, rest) = rest.split_once('<')?;
        let (from, to) = rest
            .strip_suffix(">' as implied by variance annotation.")?
            .split_once(">' is not assignable to type '")?;
        let to = to.strip_prefix(name)?.strip_prefix('<')?;
        if name.is_empty()
            || !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
            || [from, to].iter().any(|s| {
                s.is_empty()
                    || !s.bytes().all(|b| {
                        b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$' | b' ' | b',' | b'-')
                    })
            })
        {
            return None;
        }
        names.insert(name.to_owned());
    }
    (!names.is_empty()).then(|| names.into_iter().collect())
}

impl Feature {
    pub(crate) fn type_only(self) -> bool {
        matches!(
            self,
            Self::GenericType | Self::GenericPairType | Self::TypeLevel | Self::Variance
        )
    }

    pub(crate) fn type_contract(source: &str) -> Result<(Self, Vec<String>)> {
        let file = program::parse_checked(source)?;
        for feature in [Self::GenericType, Self::GenericPairType, Self::Variance] {
            if let Ok(names) = feature.inspect_file(&file) {
                return Ok((feature, names));
            }
        }
        Ok((Self::TypeLevel, Self::TypeLevel.inspect_file(&file)?))
    }

    pub(crate) fn check_types(
        self,
        binary: &Path,
        work: &Path,
        source: &str,
    ) -> Result<Vec<String>> {
        if !self.type_only() {
            return Err("expected a source-only type proof".into());
        }
        let file = work.join(crate::Language::Ts.snapshot());
        let roots = tempfile::tempdir_in(work)?;
        let out = Command::new(binary)
            .current_dir(work)
            .env("TSRS_FAST", "0")
            .args([
                "--ignoreConfig",
                "--strict",
                "--noEmit",
                "--noResolve",
                "--pretty",
                "false",
                "--locale",
                "en",
                "--target",
                "esnext",
                "--module",
                "esnext",
                "--moduleDetection",
                "force",
                "--typeRoots",
            ])
            .arg(roots.path())
            .arg(crate::Language::Ts.snapshot())
            .output()?;
        let rejected = if out.status.success() && out.stdout.is_empty() && out.stderr.is_empty() {
            Some(Vec::new())
        } else if self == Self::Variance && out.status.code() == Some(2) && out.stderr.is_empty() {
            variance_diagnostics(&out.stdout)
        } else {
            None
        };
        let Some(rejected) = rejected else {
            return Err(format!("type check failed\n{}", crate::output_text(out)?).into());
        };
        if fs::read(&file)? != source.as_bytes() {
            return Err("checked TypeScript snapshot changed".into());
        }
        Ok(rejected)
    }

    pub(crate) fn verify_types(
        self,
        work: &Path,
        source: &str,
        names: &[String],
        rejected: &[String],
        format: Model,
    ) -> Result<effects::Report> {
        if !self.type_only() {
            return Err("source-only verification requires a type-level reader".into());
        }
        let mut code = library::operation(format, self.model())?;
        encode_text(&mut code, "sourceText", source)?;
        group::verify(self, work, code, names, rejected)
    }
}

#[test]
fn generic_manifests_check_every_signature() -> Result<()> {
    let f = Feature::Generic;
    let valid = "export function id<T>(x: T): T { return x; }";
    assert_eq!(f.inspect(valid)?, ["id"]);
    assert_eq!(Feature::type_contract(valid)?.0, Feature::GenericType);
    for source in [
        String::new(),
        format!("{valid}{valid}"),
        format!("{valid} const x = 1;"),
        valid.replace("export ", ""),
        valid.replace("<T>", "<T,U>"),
        valid.replace("x: T", "x?: T"),
        valid.replace("x: T", "x: T, y: T"),
        valid.replace("id<T>", "id"),
        valid.replace(": T {", " {"),
        valid.replace("function", "async function"),
    ] {
        assert!(f.inspect(&source).is_err(), "{source}");
    }
    Ok(())
}

#[test]
fn alias_inventory_binds_specs_in_source_order() -> Result<()> {
    let valid = "type Id<T> = T; type check_one = [Id<1>, 1]; type Id_ensures<T extends 1> = T;";
    let (f, names) = Feature::type_contract(valid)?;
    assert_eq!(f, Feature::TypeLevel);
    assert_eq!(names, ["check_one", "Id"]);
    for bad in [
        "type Id<T> = T;",
        "type Id_ensures = 0; type Id = 0;",
        "type check_x = [0];",
        "type check_x = [0,1,2];",
        "type check_x = [0,0]; type check_x = [1,1];",
        "type check_ = [1,1];",
        "type check_x = [1,1]; function f() {}",
        "// @ts-nocheck\ntype check_f = [0,0];",
        "// @ts-expect-error\ntype check_x = [0,0];",
        "/// <reference path=\"other.ts\" />\ntype check_x = [0,0];",
    ] {
        assert!(Feature::type_contract(bad).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
fn variance_inventory_requires_annotations_without_dropping_parameters() -> Result<()> {
    let text = "interface Both<in out T>{ x:T } type Mixed<A, out X> = (a:A) => X;";
    let (f, names) = Feature::type_contract(text)?;
    assert_eq!(f, Feature::Variance);
    assert_eq!(names, ["Both", "Mixed"]);
    for bad in [
        "type Id<T> = (x: T) => T;",
        "interface X<in T> {} interface Y<U> {}",
        "interface X<in T> {} interface X<in T> {}",
        "interface X<out T extends string> {}",
        "type Y<out T = string> = (x: T) => T;",
        "type X<out T> = { x:T }; type check_x = [1,1];",
    ] {
        assert!(Feature::Variance.inspect(bad).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
fn variance_failures_cannot_hide_other_diagnostics() {
    let error = "input.ts(4,29): error TS2636: Type 'Bad<Cache, sub-X>' is not assignable to type 'Bad<Cache, super-X>' as implied by variance annotation.\n  Types of parameters are incompatible.\n";
    assert_eq!(
        variance_diagnostics(error.as_bytes()),
        Some(vec!["Bad".into()])
    );
    for invalid in [
        String::new(),
        error.replace("input.ts", "else.ts"),
        error.replace("Bad<Cache, sub", "Other<Cache, sub"),
        error.replace("4,29", "4,0"),
        error.replace("TS2636", "TS2322"),
        format!("{error}input.ts(1,1): error TS2304: Cannot find name 'Nope'.\n"),
        format!("{error}  error TS2345: other error\n"),
        format!("{error}unexpected output\n"),
    ] {
        assert_eq!(variance_diagnostics(invalid.as_bytes()), None, "{invalid}");
    }
}
