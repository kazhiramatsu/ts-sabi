//! Keep the individual module texts and the declaration order used for
//! contract reports. Both module systems use the same closed snapshot.
use super::{commonjs, node, output::Output, path_stem, read_import, snapshot};
use crate::{
    program,
    proof::operations::{self, Feature},
    Result,
};
use std::{collections::BTreeSet, path::Path};
use tsc_syntax::{NodeArena, NodeId, SyntaxKind as K};

pub(crate) struct Source {
    pub name: String,
    pub text: String,
    names: Vec<String>,
}

pub(crate) struct ContractProject {
    pub feature: Feature,
    pub modules: Vec<Source>,
    pub names: Vec<String>,
}

// An export * as binding publishes a name, but does not introduce a
// lexical variable. An import alias does the reverse. The Lean reader
// retains both the external and local names and resolves every use.
fn parse_es(a: &NodeArena, text: &str, mut items: &[NodeId]) -> Result<(Vec<String>, Vec<String>)> {
    let mut imports = Vec::new();
    let mut locals = BTreeSet::new();
    let mut forwarded = BTreeSet::new();
    while let [id, rest @ ..] = items {
        let stmt = a.node(*id);
        if stmt.kind == K::ImportDeclaration {
            let binding = read_import(a, *id, text, true)?;
            for local in binding.names.into_iter().chain(binding.namespace) {
                if !locals.insert(local) {
                    return Err("duplicate imported binding".into());
                }
            }
            imports.push(binding.file);
        } else if let Some(export) = stmt.as_export_declaration() {
            let ns = node(a, export.export_clause)?
                .as_namespace_export()
                .ok_or("expected export * as name from './name.js';")?;
            if export.attributes.is_some()
                || export.modifiers.is_some()
                || export.is_type_only
                || !text
                    .get(..stmt.end as usize)
                    .is_some_and(|s| s.ends_with(';'))
                || !forwarded.insert(program::ident(a, ns.name)?)
            {
                return Err("expected a distinct namespace export with a literal path".into());
            }
            imports.push(path_stem(a, export.module_specifier, text)?);
        } else {
            break;
        }
        items = rest;
    }
    let mut public = !forwarded.is_empty();
    for &id in items {
        let n = a.node(id);
        let (name, modifiers) = n
            .as_function_declaration()
            .map(|d| (d.name, d.modifiers))
            .or_else(|| n.as_class_declaration().map(|d| (d.name, d.modifiers)))
            .or_else(|| n.as_module_declaration().map(|d| (d.name, d.modifiers)))
            .ok_or("expected a function, class or namespace after the import section")?;
        let name = program::ident(a, name)?;
        if locals.contains(name) {
            return Err(format!("declaration conflicts with import {name}").into());
        }
        if let Some(mods) = modifiers {
            if !matches!(a.node_array(mods).nodes, [id] if a.node(*id).kind == K::ExportKeyword)
                || forwarded.contains(name)
            {
                return Err(format!("unsupported or conflicting export {name}").into());
            }
            public = true;
        }
    }
    if !public {
        return Err("expected a public export in every ES module".into());
    }
    Ok((operations::namespace_project_names(a, items)?, imports))
}

impl ContractProject {
    pub(crate) fn load(path: &Path, feature: Feature) -> Result<Self> {
        let parse = match feature {
            Feature::NamespaceProject => parse_es,
            Feature::CommonJsProject => commonjs::parse,
            _ => return Err("expected a module contract project".into()),
        };
        let (_, modules) = snapshot::load(path, |name, text| {
            let file = program::parse_checked(&text)?;
            let a = &file.arena;
            let root = a
                .node(file.root)
                .as_source_file()
                .ok_or("missing module root")?;
            let items = a
                .node_array(root.statements.ok_or("missing module statements")?)
                .nodes;
            let (names, imports) = parse(a, &text, items)?;
            Ok((Source { name, text, names }, imports))
        })?;
        let names: Vec<_> = modules
            .iter()
            .flat_map(|m| m.names.iter().map(|id| format!("{}.ts.{id}", m.name)))
            .collect();
        if names.is_empty() {
            return Err("expected at least one implementation with a contract".into());
        }
        Ok(Self {
            feature,
            modules,
            names,
        })
    }

    fn snapshot(&self) -> snapshot::Snapshot<'_> {
        snapshot::Snapshot {
            format: self.feature.target(),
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
    use crate::{project::artifacts, ROOT};
    use std::fs;

    fn load(entry: &Path) -> Result<ContractProject> {
        ContractProject::load(entry, Feature::NamespaceProject)
    }

    const ENTRY: &str = include_str!("../../../../proofs/namespace/project/invoice.ts");
    const TAXES: &str = include_str!("../../../../proofs/namespace/project/taxes.ts");
    const ADJUST: &str = include_str!("../../../../proofs/namespace/project/adjustments.ts");

    #[test]
    fn namespace_project_reports_each_original_implementation_once() -> Result<()> {
        let dir = ROOT.join("proofs/namespace/project");
        let shop = load(&dir.join("shop.ts"))?;
        assert_eq!(
            shop.modules
                .iter()
                .map(|m| m.name.as_str())
                .collect::<Vec<_>>(),
            ["amounts", "tools", "bundle", "shop"]
        );
        assert_eq!(
            shop.names,
            [
                "amounts.ts.Money.add",
                "amounts.ts.Money.twice",
                "amounts.ts.fee",
                "tools.ts.Rates.bump",
                "shop.ts.charge",
                "shop.ts.main",
            ]
        );
        // A barrel contributes routes but no synthetic contracts.
        assert_eq!(load(&dir.join("bundle.ts"))?.names, &shop.names[..4]);
        assert_eq!(
            load(&dir.join("invoice.ts"))?.names,
            [
                "adjustments.ts.offset",
                "adjustments.ts.adjust",
                "invoice.ts.total"
            ]
        );
        Ok(())
    }

    #[test]
    fn namespace_project_rejects_open_graphs_and_ambiguous_bindings() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let entry = dir.path().join("invoice.ts");
        let barrel = dir.path().join("taxes.ts");
        let dep = dir.path().join("adjustments.ts");
        fs::write(&entry, ENTRY)?;
        fs::write(&barrel, TAXES)?;
        assert!(load(&entry).is_err());
        fs::write(&dep, ADJUST)?;
        load(&entry)?;
        for bad in [
            ENTRY.replace("./taxes.js", "taxes"),
            ENTRY.replace("./taxes.js", "../taxes.js"),
            ENTRY.replace("./taxes.js", "./ta\\u0078es.js"),
            ENTRY.replace("import {", "import type {"),
            ENTRY.replace("localTax }", "type localTax }"),
            ENTRY.replace("localTax }", "localTax as total }"),
            ENTRY.replace("localTax }", "localTax, localTax }"),
            ENTRY.replace("localTax }", "localTax as alias, localTax as alias }"),
            ENTRY.replace("{ localTax } from ", ""),
            ENTRY.replace("{ localTax }", "localTax"),
            ENTRY.replace("taxes.js\";", "taxes.js\" with { type: \"json\" };"),
            ENTRY.replace("taxes.js\";", "taxes.js\""),
            ENTRY.replace("total_ensures", "wrong_ensures"),
            ENTRY.replace("2n + localTax.adjust(x)", "import('./taxes.js')"),
            format!("// @ts-nocheck\n{ENTRY}"),
            format!("{ENTRY}\nimport * as again from './adjustments.js';"),
            format!("{ENTRY}\nconsole.log('extra');"),
            format!("export * as total from './taxes.js';\n{ENTRY}"),
        ] {
            fs::write(&entry, &bad)?;
            assert!(load(&entry).is_err(), "{bad}");
        }
        fs::write(&entry, ENTRY)?;
        for bad in [
            "export * from './adjustments.js';",
            "export { adjust as localTax } from './adjustments.js';",
            "export type * as localTax from './adjustments.js';",
            "export * as localTax from './adjustments.js' with { type: 'json' };",
            "export * as localTax from './adjustments.js'",
            "export * as localTax from './adjustments.js'; export * as localTax from './adjustments.js';",
            "export * as localTax from './invoice.js';",
            "export * as localTax from './taxes.js';",
            "export * as localTax from './adjus\\u0074ments.js';",
        ] {
            fs::write(&barrel, bad)?;
            assert!(load(&entry).is_err(), "{bad}");
        }
        #[cfg(unix)]
        {
            fs::write(&barrel, TAXES)?;
            let target = dir.path().join("other.ts");
            fs::rename(&dep, &target)?;
            std::os::unix::fs::symlink(&target, &dep)?;
            assert!(load(&entry).is_err());
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the release compiler and pinned TypeScript"]
    fn namespace_project_uses_only_captured_sources_and_exact_js() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let work = tempfile::tempdir()?;
        let entry = dir.path().join("invoice.ts");
        let dep = dir.path().join("adjustments.ts");
        fs::write(&entry, ENTRY)?;
        fs::write(dir.path().join("taxes.ts"), TAXES)?;
        fs::write(&dep, ADJUST)?;
        fs::write(dir.path().join("other.ts"), "not part of the graph")?;
        let p = load(&entry)?;
        fs::write(entry, "changed entry")?;
        fs::write(dep, "changed dependency")?;
        for binary in [crate::compiler(), ROOT.join("target/typescript7/bin/tsc")] {
            p.check_with(work.path(), &binary)?;
        }
        let js = p.emit(work.path())?;
        assert_eq!(js.len(), 3);
        assert!(js[0].text.contains("return n - 1n;"));
        assert!(js[1]
            .text
            .contains("export * as localTax from \"./adjustments.js\";"));
        assert!(js[2]
            .text
            .contains("import { localTax } from \"./taxes.js\";"));
        let out = work.path().join("snapshot");
        artifacts::save(&out, &js)?;
        artifacts::check(&out, &js)?;
        for module in &js {
            let file = out.join(format!("{}.js", module.name));
            fs::write(&file, format!("{} ", module.text))?;
            assert!(artifacts::check(&out, &js).is_err());
            fs::write(&file, &module.text)?;
        }
        Ok(())
    }
}
