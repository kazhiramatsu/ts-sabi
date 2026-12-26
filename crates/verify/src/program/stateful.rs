//! Check the module surface using the compiler's parser before invoking
//! the compiler. Lean reads the original text again, including all bodies.
use super::{declarations, ident, parse_checked, required, Result, K};
use std::collections::BTreeSet;
use tsc_types::NodeFlags;

#[derive(Debug)]
pub(crate) struct Surface {
    pub cells: Vec<&'static str>,
    pub functions: Vec<(&'static str, usize)>,
}

pub(crate) fn inspect(source: &str) -> Result<Surface> {
    inspect_file(&parse_checked(source)?)
}

pub(crate) fn inspect_file(file: &tsc_syntax::SourceFile) -> Result<Surface> {
    let a = &file.arena;
    let root = required(a.node(file.root).as_source_file())?;
    let statements = a.node_array(required(root.statements)?).nodes;
    let mut items = Vec::new();
    let mut cells = Vec::new();
    let mut names = BTreeSet::new();
    for &id in statements {
        let stmt = a.node(id);
        if stmt.as_function_declaration().is_some() {
            items.push(id);
            continue;
        }
        let var = stmt
            .as_variable_statement()
            .ok_or("expected a let binding or a function")?;
        if !items.is_empty() || var.modifiers.is_some() {
            return Err("declare private bigint bindings before all functions".into());
        }
        let list = a.node(required(var.declaration_list)?);
        if (list.flags & NodeFlags::BLOCK_SCOPED.bits()) != NodeFlags::LET.bits() {
            return Err("expected a let binding".into());
        }
        let decls = required(list.as_variable_declaration_list())?;
        let &[decl] = a.node_array(required(decls.declarations)?).nodes else {
            return Err("declare one mutable binding per statement".into());
        };
        let decl = required(a.node(decl).as_variable_declaration())?;
        let name = ident(a, decl.name)?;
        if !names.insert(name) {
            return Err(format!("duplicate declaration {name}"));
        }
        if decl.exclamation_token.is_some()
            || decl
                .r#type
                .is_some_and(|ty| a.node(ty).kind != K::BigIntKeyword)
        {
            return Err(format!("{name}: expected bigint"));
        }
        let mut init = a.node(required(decl.initializer)?);
        if let Some(p) = init.as_prefix_unary_expression() {
            if p.operator == K::MinusToken {
                init = a.node(required(p.operand)?);
            }
        }
        if init.kind != K::BigIntLiteral {
            return Err(format!("{name}: expected a bigint literal initializer"));
        }
        cells.push(name);
    }

    if items.is_empty() {
        return Err("expected at least one function and its specification".into());
    }
    let mut functions = Vec::new();
    for f in declarations::collect(a, &items)? {
        let name = f.name;
        if !names.insert(name) {
            return Err(format!("duplicate declaration {name}"));
        }
        let spec = name.ends_with("_ensures") || name.ends_with("_throws");
        let result = if spec {
            K::BooleanKeyword
        } else {
            K::BigIntKeyword
        };
        if a.node(f.result).kind != result {
            return Err(format!(
                "{name}: expected a bigint implementation or boolean specification"
            ));
        }
        let params = a.node_array(f.params).nodes;
        let mut bindings = BTreeSet::new();
        for &id in params {
            let p = required(a.node(id).as_parameter())?;
            if p.modifiers.is_some()
                || p.question_token.is_some()
                || p.dot_dot_dot_token.is_some()
                || p.initializer.is_some()
                || a.node(required(p.r#type)?).kind != K::BigIntKeyword
            {
                return Err(format!("{name}: expected required bigint parameters"));
            }
            let param = ident(a, p.name)?;
            if cells.contains(&param) || !bindings.insert(param) {
                return Err(format!("{name}: duplicate or shadowed parameter {param}"));
            }
        }
        functions.push((name, params.len()));
    }
    Ok(Surface { cells, functions })
}

// A separate surface for a function acting on two possibly aliased cells.
// The independent reader checks the precise field, statement sequence,
// types, parameter identities and predicate syntax on the entire file.
pub(crate) fn inspect_heap(source: &str) -> Result<&'static str> {
    inspect_heap_file(&parse_checked(source)?)
}

pub(crate) fn inspect_heap_file(file: &tsc_syntax::SourceFile) -> Result<&'static str> {
    let a = &file.arena;
    let root = required(a.node(file.root).as_source_file())?;
    let [cell, main, post] = a.node_array(required(root.statements)?).nodes else {
        return Err("expected Cell, one implementation and its specification".into());
    };
    let cell = required(a.node(*cell).as_interface_declaration())?;
    if ident(a, cell.name)? != "Cell"
        || cell.modifiers.is_some()
        || cell.heritage_clauses.is_some()
        || cell.type_parameters.is_some()
        || a.node(*main).as_function_declaration().is_none()
        || a.node(*post).as_function_declaration().is_none()
    {
        return Err("expected a plain Cell interface and two functions".into());
    }
    let functions = declarations::collect(a, &[*main, *post])?;
    let implementation = &functions[0];
    let contract = &functions[1];
    if !implementation.exported
        || contract.exported
        || contract.name != format!("{}_ensures", implementation.name)
        || a.node_array(implementation.params).nodes.len() != 3
        || a.node_array(contract.params).nodes.len() != 6
    {
        return Err(
            "expected one exported cell operation and its private six-parameter _ensures".into(),
        );
    }
    Ok(implementation.name)
}
