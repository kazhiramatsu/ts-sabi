//! Closed CommonJS projects use only local import-equals declarations.
//! The project reader in Lean checks the order, both graphs and the
//! actual export paths. A private function still contributes a contract.
use super::{node, output::Output, path_stem, snapshot};
use crate::{program, proof::operations, ModuleTarget, Result};
use std::{collections::BTreeSet, path::Path};

pub(crate) struct Source {
    pub name: String,
    pub text: String,
    names: Vec<String>,
}

pub(crate) struct CommonJs {
    pub modules: Vec<Source>,
    pub names: Vec<String>,
}

fn parse(name: String, text: String) -> Result<(Source, Vec<String>)> {
    let file = program::parse_checked(&text)?;
    let a = &file.arena;
    let root = a
        .node(file.root)
        .as_source_file()
        .ok_or("missing CommonJS root")?;
    let mut items = a
        .node_array(root.statements.ok_or("missing CommonJS statements")?)
        .nodes;
    let mut imports = Vec::new();
    let mut bindings = BTreeSet::new();
    while let [id, tail @ ..] = items {
        let stmt = a.node(*id);
        let Some(import) = stmt.as_import_equals_declaration() else {
            break;
        };
        let binding = program::ident(a, import.name)?;
        if import.is_type_only
            || import.modifiers.is_some()
            || !text
                .get(..stmt.end as usize)
                .is_some_and(|s| s.ends_with(';'))
            || !bindings.insert(binding)
        {
            return Err("expected a unique import name = require('./name.js');".into());
        }
        let path = node(a, import.module_reference)?
            .as_external_module_reference()
            .ok_or("expected a literal require path")?;
        imports.push(path_stem(a, path.expression, &text)?);
        items = tail;
    }
    let names = operations::commonjs_names(a, items)?
        .into_iter()
        .map(|id| format!("{name}.ts.{id}"))
        .collect();
    Ok((Source { name, text, names }, imports))
}

impl CommonJs {
    pub(crate) fn load(path: &Path) -> Result<Self> {
        let (_, modules) = snapshot::load(path, parse)?;
        let names = modules
            .iter()
            .flat_map(|m| m.names.iter().cloned())
            .collect();
        Ok(Self { modules, names })
    }

    fn snapshot(&self) -> snapshot::Snapshot<'_> {
        snapshot::Snapshot {
            format: ModuleTarget::CommonJs,
            modules: self
                .modules
                .iter()
                .map(|m| (m.name.as_str(), m.text.as_str()))
                .collect(),
        }
    }

    pub(crate) fn check_with(&self, work: &Path, binary: &Path) -> Result<()> {
        self.snapshot().check_with(work, binary)
    }

    pub(crate) fn emit(&self, work: &Path) -> Result<Vec<Output>> {
        self.snapshot().emit(work)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ROOT;
    use std::fs;

    const AMOUNTS: &str = include_str!("../../../../proofs/commonjs/project/amounts.ts");
    const DOUBLE: &str = include_str!("../../../../proofs/commonjs/project/double.ts");

    #[test]
    fn commonjs_reuses_dependencies_and_qualifies_private_names() -> Result<()> {
        let root = ROOT.join("proofs/commonjs/project");
        let project = CommonJs::load(&root.join("app.ts"))?;
        assert_eq!(
            project.names,
            [
                "amounts.ts.Money.add",
                "double.ts.twice",
                "app.ts.Money.increment",
                "app.ts.Money.charge",
                "app.ts.Money.main"
            ]
        );
        assert_eq!(project.modules.len(), 3);
        let bill = CommonJs::load(&root.join("bill.ts"))?;
        assert_eq!(
            bill.names,
            [
                "rates.ts.Billing.Tax.offset",
                "rates.ts.Billing.Tax.adjust",
                "bill.ts.bill"
            ]
        );
        Ok(())
    }

    #[test]
    fn commonjs_rejects_ambiguous_or_incomplete_snapshots() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let main = dir.path().join("double.ts");
        let dep = dir.path().join("amounts.ts");
        fs::write(&main, DOUBLE)?;
        assert!(CommonJs::load(&main).is_err());
        fs::write(&dep, AMOUNTS)?;
        CommonJs::load(&main)?;
        for bad in [
            DOUBLE.replace("./amounts.js", "../amounts.js"),
            DOUBLE.replace("./amounts.js", "amounts"),
            DOUBLE.replace("./amounts.js", "./double.js"),
            DOUBLE.replace("./amounts.js", "./amoun\\u0074s.js"),
            DOUBLE.replace("import Amounts", "import type Amounts"),
            DOUBLE.replace("import Amounts", "export import Amounts"),
            DOUBLE.replace("twice_ensures", "wrong_ensures"),
            format!("import Amounts = require('./amounts.js');\n{DOUBLE}"),
            format!("// @ts-nocheck\n{DOUBLE}"),
            format!("{DOUBLE}\nconsole.log('extra');"),
        ] {
            fs::write(&main, &bad)?;
            assert!(CommonJs::load(&main).is_err(), "{bad}");
        }
        fs::write(&main, DOUBLE)?;
        fs::write(
            &dep,
            format!("import Loop = require('./double.js');\n{AMOUNTS}"),
        )?;
        assert!(CommonJs::load(&main).is_err());
        #[cfg(unix)]
        {
            fs::remove_file(&dep)?;
            std::os::unix::fs::symlink(&main, &dep)?;
            assert!(CommonJs::load(&main).is_err());
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the release compiler and pinned TypeScript"]
    fn commonjs_emission_uses_the_captured_files() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let work = tempfile::tempdir()?;
        fs::write(dir.path().join("amounts.ts"), AMOUNTS)?;
        let main = dir.path().join("double.ts");
        fs::write(&main, DOUBLE)?;
        let project = CommonJs::load(&main)?;
        fs::write(&main, "invalid after snapshot")?;
        for binary in [crate::compiler(), ROOT.join("target/typescript7/bin/tsc")] {
            project.check_with(work.path(), &binary)?;
        }
        let outputs = project.emit(work.path())?;
        assert_eq!(outputs.len(), 2);
        assert!(outputs[1].text.contains("require(\"./amounts.js\")"));
        assert!(outputs[1].text.contains("module.exports = twice;"));
        Ok(())
    }
}
