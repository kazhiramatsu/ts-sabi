//! Take one snapshot of the named, local ES modules reachable from the
//! entry. Rust proposes a dependency order. Lean checks it against the
//! imports in every original source file.
mod access;
mod commonjs;
mod contracts;
pub(crate) use contracts::ContractProject;
pub(crate) mod artifacts;
pub(crate) mod compare;
pub(crate) mod output;
mod snapshot;
use crate::{compiler, program, typecheck, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use tsc_syntax::{NodeArena, NodeId};

#[derive(Debug, PartialEq, Eq)]
struct Import {
    file: String,
    namespace: Option<String>,
    names: Vec<String>,
}

#[derive(Debug)]
struct Value {
    name: String,
    exported: bool,
    guard: bool,
}

#[derive(Debug)]
pub(crate) struct Module {
    pub name: String,
    pub text: String,
    /// Byte position after the last import. Certificates use Unicode scalars.
    pub offset: usize,
    resolved: Option<String>,
    imports: Vec<Import>,
    values: Vec<Value>,
    types: Vec<String>,
    nonlocal_types: BTreeSet<String>,
}

pub(crate) struct Project {
    pub entry: String,
    pub modules: Vec<Module>,
    pub joined: String,
}

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .enumerate()
            .all(|(i, b)| b.is_ascii_alphanumeric() || b == b'_' || (b == b'-' && i != 0))
}

fn node(a: &NodeArena, id: Option<NodeId>) -> Result<&tsc_syntax::Node> {
    Ok(a.node(id.ok_or("missing node in module declaration")?))
}

fn import(a: &NodeArena, id: NodeId, text: &str) -> Result<Import> {
    read_import(a, id, text, false)
}

fn read_import(a: &NodeArena, id: NodeId, text: &str, aliases: bool) -> Result<Import> {
    let stmt = a.node(id);
    let data = stmt.as_import_declaration().ok_or("expected an import")?;
    if data.modifiers.is_some()
        || data.attributes.is_some()
        || text
            .get(..stmt.end as usize)
            .is_none_or(|s| !s.ends_with(';'))
    {
        return Err("expected a plain import ending in a semicolon".into());
    }
    let clause = node(a, data.import_clause)?
        .as_import_clause()
        .ok_or("expected a value import")?;
    if clause.name.is_some() || clause.is_type_only || clause.phase_modifier.is_some() {
        return Err("expected a plain value import".into());
    }
    let bindings = node(a, clause.named_bindings)?;
    let mut names = Vec::new();
    let namespace = if let Some(ns) = bindings.as_namespace_import() {
        Some(program::ident(a, ns.name)?.to_owned())
    } else {
        let named = bindings
            .as_named_imports()
            .ok_or("expected named imports")?;
        for &id in a.node_array(named.elements.ok_or("missing imports")?).nodes {
            let item = a
                .node(id)
                .as_import_specifier()
                .ok_or("expected an import name")?;
            if item.is_type_only || (!aliases && item.property_name.is_some()) {
                return Err("import aliases and type imports are unsupported".into());
            }
            if let Some(original) = item.property_name {
                program::ident(a, Some(original))?;
            }
            names.push(program::ident(a, item.name)?.to_owned());
        }
        if names.is_empty() {
            return Err("expected at least one imported value".into());
        }
        None
    };
    let file = path_stem(a, data.module_specifier, text)?;
    Ok(Import {
        file,
        namespace,
        names,
    })
}

fn path_stem(a: &NodeArena, id: Option<NodeId>, text: &str) -> Result<String> {
    let spec = node(a, id)?;
    let literal = spec
        .as_string_literal()
        .ok_or("expected a literal module path")?;
    let start = tsc_syntax::skip_trivia(text, spec.pos as usize);
    let raw = text
        .get(start..spec.end as usize)
        .ok_or("invalid module path")?;
    let path = a.text_str(literal.text).ok_or("invalid module path")?;
    let Some(file) = path.strip_prefix("./").and_then(|s| s.strip_suffix(".js")) else {
        return Err("use a local module path of the form './name.js'".into());
    };
    if !valid_name(file) || (raw != format!("'{path}'") && raw != format!("\"{path}\"")) {
        return Err("expected an unescaped module name in the entry directory".into());
    }
    Ok(file.to_owned())
}

impl Module {
    fn parse(name: String, text: String) -> Result<Self> {
        let file = program::parse_checked(&text)?;
        let a = &file.arena;
        let root = a
            .node(file.root)
            .as_source_file()
            .ok_or("missing source file")?;
        let mut statements = a
            .node_array(root.statements.ok_or("missing statements")?)
            .nodes;
        let mut imports = Vec::new();
        let mut offset = 0;
        while let [id, rest @ ..] = statements {
            if a.node(*id).as_import_declaration().is_none() {
                break;
            }
            imports.push(import(a, *id, &text)?);
            offset = a.node(*id).end as usize;
            statements = rest;
        }
        let resolved = access::resolve(a, statements, &text[offset..], &mut imports)?;
        let types = statements
            .iter()
            .filter_map(|&id| {
                let node = a.node(id);
                node.as_type_alias_declaration()
                    .map(|ty| ty.name)
                    .or_else(|| node.as_interface_declaration().map(|ty| ty.name))
            })
            .map(|name| program::ident(a, name).map(str::to_owned))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        // An ambient TypeScript name (e.g. Date) could be captured by a
        // different module's private alias after concatenation. This
        // fragment only admits references to aliases in the current file.
        let functions = program::declarations::collect(a, statements)?;
        let mut nonlocal_types = BTreeSet::new();
        for &statement in statements {
            let parent = a.node(statement);
            let params = parent
                .as_type_alias_declaration()
                .and_then(|t| t.type_parameters)
                .or_else(|| {
                    parent
                        .as_interface_declaration()
                        .and_then(|t| t.type_parameters)
                });
            let formals = program::type_parameters(a, params)?;
            let mut pending = vec![(statement, formals)];
            while let Some((id, bound)) = pending.pop() {
                let node = a.node(id);
                if let Some(query) = node.as_type_query() {
                    let name = program::ident(a, query.expr_name)?;
                    if !functions.iter().any(|f| f.name == name) {
                        return Err(format!("typeof {name} needs a local function").into());
                    }
                }
                if let Some(reference) =
                    node.as_type_reference().map(|r| r.type_name).or_else(|| {
                        node.as_expression_with_type_arguments()
                            .map(|r| r.expression)
                    })
                {
                    let name = program::ident(a, reference)?;
                    if !types.iter().any(|ty| ty == name)
                        && !bound.contains(&name)
                        && !program::builtin_type(name)
                    {
                        nonlocal_types.insert(name.to_owned());
                    }
                }
                // A mapped key belongs to the value type. An inferred
                // element belongs to the true arm, never to the fallback.
                let binding = if let Some(m) = node.as_mapped_type() {
                    m.type_parameter
                        .and_then(|p| a.node(p).as_type_parameter())
                        .and_then(|p| program::ident(a, p.name).ok())
                        .zip(m.r#type)
                } else if let Some(test) = node.as_conditional_type() {
                    test.extends_type
                        .and_then(|t| program::inferred_element(a, t).ok())
                        .zip(test.true_type)
                } else {
                    None
                };
                tsc_syntax::for_each_child(a, node, |child| {
                    let mut scope = bound.clone();
                    if let Some((binder, body)) = binding {
                        if body == child {
                            scope.push(binder);
                        }
                    }
                    pending.push((child, scope));
                    false
                });
            }
        }
        if functions.is_empty() {
            return Err("each module must implement a function or a guard".into());
        }
        let values = functions
            .into_iter()
            .map(|f| Value {
                name: f.name.into(),
                exported: f.exported,
                guard: f.predicate,
            })
            .collect();
        Ok(Self {
            name,
            text,
            offset,
            resolved,
            imports,
            values,
            types,
            nonlocal_types,
        })
    }

    pub fn body(&self) -> &str {
        self.resolved
            .as_deref()
            .unwrap_or(&self.text[self.offset..])
    }

    fn owns(&self, name: &str) -> bool {
        self.values.iter().any(|v| v.name == name)
    }

    fn visible(&self, from: &str, name: &str) -> bool {
        self.name == from
            || self
                .imports
                .iter()
                .any(|i| i.file == from && i.names.iter().any(|n| n == name))
    }
}

impl Project {
    pub fn load(path: &Path) -> Result<Self> {
        let (entry, modules) = snapshot::load(path, |name, text| {
            let unit = Module::parse(name, text)?;
            let dependencies = unit.imports.iter().map(|i| i.file.clone()).collect();
            Ok((unit, dependencies))
        })?;
        let mut joined = String::new();
        for module in &modules {
            joined.push_str(module.body());
            joined.push('\n');
        }
        let project = Self {
            entry,
            modules,
            joined,
        };
        project.check_names()?;
        Ok(project)
    }

    fn check_names(&self) -> Result<()> {
        let mut owners = BTreeMap::new();
        for unit in &self.modules {
            for name in unit.types.iter().chain(unit.values.iter().map(|v| &v.name)) {
                if let Some(prev) = owners.insert(name, &unit.name) {
                    return Err(
                        format!("duplicate name {name} in {prev}.ts and {}.ts", unit.name).into(),
                    );
                }
                if matches!(
                    name.as_str(),
                    "undefined"
                        | "BigInt"
                        | "Number"
                        | "Boolean"
                        | "Object"
                        | "Math"
                        | "Infinity"
                        | "NaN"
                        | "Array"
                        | "String"
                ) {
                    return Err(format!(
                        "{}: cannot shadow the global {name} in a project",
                        unit.name
                    )
                    .into());
                }
            }
            for v in &unit.values {
                if !v.guard {
                    let partner = v
                        .name
                        .strip_suffix("_ensures")
                        .map(str::to_owned)
                        .unwrap_or_else(|| format!("{}_ensures", v.name));
                    if !unit.owns(&partner) {
                        return Err(format!(
                            "{}.ts: missing local declaration {partner}",
                            unit.name
                        )
                        .into());
                    }
                }
            }
            let mut imports = BTreeSet::new();
            for dep in &unit.imports {
                let origin = self
                    .modules
                    .iter()
                    .find(|m| m.name == dep.file)
                    .ok_or("missing module")?;
                for name in &dep.names {
                    if !imports.insert(name) {
                        return Err(format!("{}.ts: duplicate import {name}", unit.name).into());
                    }
                    if !origin.values.iter().any(|f| f.exported && f.name == *name) {
                        return Err(
                            format!("{}.ts does not export the value {name}", dep.file).into()
                        );
                    }
                }
            }
        }
        Ok(())
    }

    pub fn translate(&self) -> Result<program::Program> {
        for unit in &self.modules {
            if let Some(name) = unit.nonlocal_types.first() {
                return Err(format!("{}.ts: type {name} is not a local alias", unit.name).into());
            }
        }
        let mut program = program::translate(&self.joined)?;
        let declarations = self
            .modules
            .iter()
            .flat_map(|m| m.values.iter().map(move |v| (m, v)))
            .collect::<Vec<_>>();
        if declarations.len() != program.manifest.len() {
            return Err("joined declarations do not match the individual files".into());
        }
        for (id, (unit, value)) in declarations.iter().enumerate() {
            program
                .locations
                .insert(id, format!("{} in {}.ts", value.name, unit.name));
        }
        for &(caller, callee) in &program.edges {
            let (here, f) = declarations[caller];
            let (there, g) = declarations[callee];
            if !here.visible(&there.name, &g.name) {
                return Err(format!(
                    "{}.ts: {} calls {} without a direct import from {}.ts",
                    here.name, f.name, g.name, there.name
                )
                .into());
            }
        }
        Ok(program)
    }

    fn snapshot(&self) -> snapshot::Snapshot<'_> {
        snapshot::Snapshot {
            format: crate::ModuleTarget::Es,
            modules: self
                .modules
                .iter()
                .map(|m| (m.name.as_str(), m.text.as_str()))
                .collect(),
        }
    }

    pub fn check(&self, work: &Path) -> Result<()> {
        self.check_with(work, &compiler())
    }

    pub fn check_with(&self, work: &Path, binary: &Path) -> Result<()> {
        self.snapshot().check_with(work, binary)?;
        let snapshot = work.join("input.ts");
        fs::write(&snapshot, &self.joined)?;
        typecheck(binary, &snapshot)
    }
}
