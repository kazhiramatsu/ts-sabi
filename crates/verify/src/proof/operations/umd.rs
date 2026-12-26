//! Bind the ambient API to a legacy-mode UMD implementation. Compile
//! each snapshot in isolation so that the declaration cannot supply
//! missing bindings to the implementation, or vice versa.
use super::{group, program, Result, K};
use std::{fs, path::Path};
use tsc_syntax::{NodeArena, NodeId};

#[derive(Debug)]
pub(crate) struct Declaration(String);

impl Declaration {
    pub(crate) fn read(path: &Path) -> Result<Self> {
        if !path.to_string_lossy().ends_with(".d.ts") {
            return Err("expected a UMD declaration file (.d.ts)".into());
        }
        let text = fs::read_to_string(path)?;
        let file = program::parse_declaration(&text)?;
        let a = &file.arena;
        let body = a
            .node(file.root)
            .as_source_file()
            .and_then(|f| f.statements)
            .ok_or("missing UMD declarations")?;
        let [first, rest @ ..] = a.node_array(body).nodes else {
            return Err("empty UMD declaration".into());
        };
        if a.node(*first).kind != K::NamespaceExportDeclaration
            || rest.is_empty()
            || !rest.iter().all(|&id| {
                matches!(
                    a.node(id).kind,
                    K::FunctionDeclaration | K::ModuleDeclaration | K::ExportAssignment
                )
            })
        {
            return Err("expected export as namespace followed by the UMD API".into());
        }
        Ok(Self(text))
    }

    pub(crate) fn text(&self) -> &str {
        &self.0
    }

    pub(crate) fn check(&self, binary: &Path, work: &Path) -> Result<()> {
        let dir = tempfile::tempdir_in(work)?;
        let file = dir.path().join("api.d.ts");
        fs::write(&file, self.text())?;
        crate::typecheck_for(binary, &file, crate::ModuleTarget::Script)
    }
}

// Read the complete factory body, including non-exported functions.
// The Lean reader additionally checks the wrapper, the public names,
// parameter types, result types, and the exact emission.
pub(super) fn names(a: &NodeArena, items: &[NodeId]) -> Result<Vec<String>> {
    let [module, define, global, wrapper] = items else {
        return Err("expected the UMD host declarations and one wrapper".into());
    };
    if ![module, define, global]
        .iter()
        .all(|&&id| a.node(id).kind == K::VariableStatement)
    {
        return Err("expected UMD host variables".into());
    }
    let args = a
        .node(*wrapper)
        .as_expression_statement()
        .and_then(|stmt| stmt.expression)
        .and_then(|id| a.node(id).as_call_expression())
        .and_then(|call| call.arguments)
        .ok_or("expected an invocation of the UMD wrapper")?;
    let [arg] = a.node_array(args).nodes else {
        return Err("expected one UMD factory argument".into());
    };
    let body = a
        .node(*arg)
        .as_function_expression()
        .and_then(|f| f.body)
        .and_then(|id| a.node(id).as_block())
        .and_then(|block| block.statements)
        .ok_or("expected a UMD factory body")?;
    let [functions @ .., ret] = a.node_array(body).nodes else {
        return Err("missing UMD exports".into());
    };
    if a.node(*ret).kind != K::ReturnStatement
        || functions
            .iter()
            .any(|&id| a.node(id).kind != K::FunctionDeclaration)
    {
        return Err("expected UMD factory functions followed by a return".into());
    }
    group::scoped_names(a, functions)
}
