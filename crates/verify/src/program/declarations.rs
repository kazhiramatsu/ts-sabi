//! Enumerate the whole file before attempting to pair contracts. Top-level
//! initializers may only create closures. No function body runs before all
//! lexical bindings are initialized.
use super::{ident, required, NodeArena, NodeId, Result, K};
use std::collections::BTreeSet;
use tsc_syntax::NodeArrayId;
use tsc_types::NodeFlags;

pub(crate) struct Function {
    pub index: usize,
    pub name: &'static str,
    pub name_node: NodeId,
    pub params: NodeArrayId,
    pub result: NodeId,
    pub body: NodeId,
    pub predicate: bool,
    pub exported: bool,
    arrow: bool,
}

pub(super) fn plain(a: &NodeArena, mods: Option<NodeArrayId>) -> bool {
    mods.is_none_or(|m| {
        a.node_array(m)
            .nodes
            .iter()
            .all(|&id| a.node(id).kind == K::ExportKeyword)
    })
}

impl Function {
    fn parse(a: &NodeArena, index: usize, id: NodeId) -> Result<Self> {
        let n = a.node(id);
        let (name, params, result, body, arrow, modifiers) = if let Some(f) =
            n.as_function_declaration()
        {
            if f.asterisk_token.is_some() || f.type_parameters.is_some() || !plain(a, f.modifiers) {
                return Err("expected a plain or exported function".into());
            }
            (f.name, f.parameters, f.r#type, f.body, false, f.modifiers)
        } else if let Some(v) = n.as_variable_statement() {
            let list = a.node(required(v.declaration_list)?);
            if !plain(a, v.modifiers)
                || (list.flags & NodeFlags::BLOCK_SCOPED.bits()) != NodeFlags::CONST.bits()
            {
                return Err("expected a const arrow function".into());
            }
            let declarations = required(list.as_variable_declaration_list())?;
            let &[item] = a.node_array(required(declarations.declarations)?).nodes else {
                return Err("declare one arrow per statement".into());
            };
            let decl = required(a.node(item).as_variable_declaration())?;
            let arrow = a
                .node(required(decl.initializer)?)
                .as_arrow_function()
                .ok_or("only function closures may be initialized at module scope")?;
            if decl.exclamation_token.is_some()
                || decl.r#type.is_some()
                || arrow.modifiers.is_some()
                || arrow.type_parameters.is_some()
            {
                return Err("expected a plain arrow with types on the arrow itself".into());
            }
            (
                decl.name,
                arrow.parameters,
                arrow.r#type,
                arrow.body,
                true,
                v.modifiers,
            )
        } else {
            return Err(format!("unsupported {:?}", n.kind));
        };
        let name_node = required(name)?;
        let name = ident(a, name)?;
        let result = result.ok_or_else(|| format!("{name}: missing return type"))?;
        Ok(Self {
            index,
            name,
            name_node,
            params: required(params)?,
            result,
            body: required(body)?,
            predicate: a.node(result).as_type_predicate().is_some(),
            arrow,
            exported: modifiers.is_some_and(|m| !a.node_array(m).nodes.is_empty()),
        })
    }

    pub fn manifest_entry(&self, a: &NodeArena) -> Result<String> {
        let kind = if self.arrow { "arrow" } else { "function" };
        let mut parameters = Vec::new();
        for &id in a.node_array(self.params).nodes {
            let param = required(a.node(id).as_parameter())?;
            parameters.push(
                ident(a, param.name)?
                    .chars()
                    .map(u32::from)
                    .collect::<Vec<_>>(),
            );
        }
        Ok(format!(
            "⟨{}, {:?}, {}, .{kind}, {parameters:?}⟩",
            self.index,
            self.name.chars().map(u32::from).collect::<Vec<_>>(),
            self.predicate
        ))
    }
}

pub(crate) fn export_list(
    a: &NodeArena,
    id: NodeId,
    listed: &mut BTreeSet<&'static str>,
) -> Result<()> {
    let clause = required(a.node(id).as_export_declaration())?;
    if clause.module_specifier.is_some()
        || clause.is_type_only
        || clause.modifiers.is_some()
        || clause.attributes.is_some()
    {
        return Err("expected a list of local value exports".into());
    }
    let entries = required(a.node(required(clause.export_clause)?).as_named_exports())?;
    for &item in a.node_array(required(entries.elements)?).nodes {
        let s = required(a.node(item).as_export_specifier())?;
        if s.is_type_only || s.property_name.is_some() {
            return Err("type-only and renamed exports are unsupported".into());
        }
        let name = ident(a, s.name)?;
        if !listed.insert(name) {
            return Err(format!("duplicate export {name}"));
        }
    }
    Ok(())
}

pub(crate) fn collect(a: &NodeArena, statements: &[NodeId]) -> Result<Vec<Function>> {
    let mut functions = Vec::new();
    let mut names = BTreeSet::new();
    let mut listed = BTreeSet::new();
    for (i, &id) in statements.iter().enumerate() {
        if a.node(id).kind == K::ExportDeclaration {
            export_list(a, id, &mut listed)?;
            continue;
        }
        if matches!(
            a.node(id).kind,
            K::TypeAliasDeclaration | K::InterfaceDeclaration | K::EmptyStatement
        ) {
            continue;
        }
        let f = Function::parse(a, functions.len(), id)
            .map_err(|e| format!("statement {}: {e}", i + 1))?;
        if !names.insert(f.name) {
            return Err(format!("duplicate declaration {}", f.name));
        }
        functions.push(f);
    }
    for f in &mut functions {
        if listed.remove(f.name) {
            if f.exported {
                return Err(format!("duplicate export {}", f.name));
            }
            f.exported = true;
        }
    }
    if let Some(name) = listed.first() {
        return Err(format!("export {name} requires a local function"));
    }
    Ok(functions)
}
