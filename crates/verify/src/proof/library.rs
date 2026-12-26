//! Assemble standalone certificates or share the exact same model sources
//! between many checks in one private directory. The CLI has no process-wide
//! cache. Even tests never load compiled modules from an earlier invocation.
use super::{lean, Model, Result, ECMA_MODELS, EFFECT_MODELS, MODELS, OBJECT_MODELS, ROOT};
use std::fmt::Write;
use std::fs;
use std::path::Path;

#[cfg(test)]
pub(crate) mod test_cache;

pub(super) fn append(code: &mut String, name: &str, previous: &[&str]) -> Result<()> {
    let module = fs::read_to_string(ROOT.join(format!("proofs/{name}.lean")))?;
    let mut body = module.trim_start();
    while let Some(tail) = body.strip_prefix("import ") {
        let (import, rest) = tail.split_once('\n').ok_or("missing model body")?;
        if import != "Std" && !previous.contains(&import) {
            return Err(format!("unresolved import {import} in {name}.lean").into());
        }
        body = rest;
    }
    writeln!(code, "\n-- {name}.lean\n{body}")?;
    Ok(())
}

pub(super) const STATE: &str = "EffectTraces";
pub(super) const HEAP: &str = "ObjectTransfer";

fn core(runtime: bool) -> Vec<&'static str> {
    MODELS
        .iter()
        .chain(if runtime { ECMA_MODELS } else { &[] })
        .copied()
        .collect()
}

pub(super) fn preamble(mode: Model, runtime: bool) -> Result<String> {
    if matches!(mode, Model::Batch) {
        return Ok(String::from("import HarnessCore\n"));
    }
    sources(mode, &core(runtime))
}

// Search can propose values or syntax, but cannot prove the verdict. Its
// standalone program needs the executable fragment and boundary lemmas.
// Keep the full preamble in the separately checked certificate.
pub(super) fn probe_preamble(mode: Model, runtime: bool) -> Result<String> {
    if !matches!(mode, Model::Standalone) {
        return preamble(mode, runtime);
    }
    sources(mode, &probe_models(runtime)?)
}

fn probe_models(runtime: bool) -> Result<Vec<&'static str>> {
    let mut roots = std::collections::BTreeSet::new();
    for name in ["Search", "EcmaSearch"] {
        if name == "EcmaSearch" && !runtime {
            continue;
        }
        let text = fs::read_to_string(ROOT.join(format!("proofs/{name}.lean")))?;
        roots.extend(dependencies(&text).map(str::to_owned));
    }
    roots.extend(
        [
            "Quoted",
            "BigToken",
            "NumberToken",
            "IndexNumber",
            "WhileLoop",
            "FirstLoop",
            "FoldTransform",
            "TextCapacity",
            "ScalarTemplateLaws",
        ]
        .into_iter()
        .map(str::to_owned),
    );
    if runtime {
        roots.insert("EcmaRead".into());
    }
    closure(core(runtime).into_iter(), roots)
}

fn sources(mode: Model, models: &[&str]) -> Result<String> {
    let mut code = String::from("import Std\n");
    for (index, &name) in models.iter().enumerate() {
        if matches!(mode, Model::FreshModules) {
            writeln!(code, "import {name}")?;
        } else {
            append(&mut code, name, &models[..index])?;
        }
    }
    Ok(code)
}

fn compile(work: &Path, name: &str, source: &str) -> Result<()> {
    let path = work.join(format!("{name}.lean"));
    fs::write(&path, source)?;
    let root = format!("--root={}", work.to_str().ok_or("invalid temp path")?);
    let dest = path.with_extension("olean");
    let output = lean(
        work,
        &path,
        &[&root, "-o", dest.to_str().ok_or("invalid temp path")?],
    )?;
    if !output.is_empty() {
        return Err(format!("unexpected output from {name}: {output}").into());
    }
    Ok(())
}

#[derive(Default)]
pub(crate) struct Groups {
    pub contracts: bool,
    pub runtime: bool,
    pub state: bool,
    pub objects: bool,
    pub readers: std::collections::BTreeSet<String>,
}

// Group dependencies in order. A large single elaboration unit has much higher
// peak memory, while one Lean process per source spends most of its time importing.
struct Batch {
    compiled: Vec<&'static str>,
    parent: String,
    units: Vec<(String, String)>,
}

impl Batch {
    fn new() -> Self {
        Self {
            compiled: Vec::new(),
            parent: "Std".into(),
            units: Vec::new(),
        }
    }

    // Assemble all modules, including their search code, before the first
    // Lean invocation. Edits during compilation cannot change later units.
    fn build(self, work: &Path) -> Result<()> {
        for (name, code) in self.units {
            compile(work, &name, &code)?;
        }
        Ok(())
    }

    fn extend(&mut self, root: &str, modules: &[&'static str]) -> Result<()> {
        let mut code = format!("import {}\n", self.parent);
        let mut count = 0;
        for &name in modules {
            if self.compiled.contains(&name) {
                continue;
            }
            if count == 48 || code.len() >= 275_000 {
                self.parent = format!("{root}{}", self.compiled.len());
                self.units.push((self.parent.clone(), code));
                code = format!("import {}\n", self.parent);
                count = 0;
            }
            append(&mut code, name, &self.compiled)?;
            self.compiled.push(name);
            count += 1;
        }
        self.units.push((root.to_owned(), code));
        self.parent = root.to_owned();
        Ok(())
    }
}

// Preserve the test program bodies. Only the temporary entry point's imports
// change. The regular --check still compiles all modules individually.
pub(crate) fn differential(
    work: &Path,
    selected: &[&'static str],
    scripts: &[(&str, String)],
) -> Result<()> {
    let mut batch = Batch::new();
    batch.extend("HarnessNode", selected)?;
    for (name, text) in scripts {
        let mut body = text.trim_start();
        while let Some(import) = body.strip_prefix("import ") {
            let (name, tail) = import.split_once('\n').ok_or("missing entry point body")?;
            if name != "Std" && !selected.contains(&name) {
                return Err(format!("missing differential dependency {name}").into());
            }
            body = tail;
        }
        fs::write(
            work.join(format!("{name}.lean")),
            format!("import HarnessNode\n{body}"),
        )?;
    }
    batch.build(work)
}

impl Groups {
    pub fn prepare(&self, work: &Path) -> Result<()> {
        let mut batch = Batch::new();
        if self.contracts {
            batch.extend("HarnessCore", &core(self.runtime))?;
        }
        let mut needed = self.readers.clone();
        if self.state {
            needed.insert(STATE.to_owned());
        }
        if self.objects {
            needed.insert(HEAP.to_owned());
        }
        if !needed.is_empty() {
            let extra = closure(readers(), needed)?;
            batch.extend("HarnessReaders", &extra)?;
        }
        // Searches never contribute declarations to the proof environment.
        let ecma = self.runtime || self.state || self.objects;
        let syntax = if self.runtime {
            "import HarnessCore\n"
        } else {
            "import HarnessReaders\n"
        };
        for (needed, name, imports) in [
            (self.contracts, "Search", "import HarnessCore\n"),
            (ecma, "EcmaSearch", syntax),
            (
                self.state,
                "EffectSearch",
                "import HarnessReaders\nimport EcmaSearch\n",
            ),
            (
                self.objects,
                "EffectHeapSearch",
                "import HarnessReaders\nimport EcmaSearch\n",
            ),
        ] {
            if needed {
                let mut code = imports.to_owned();
                append(&mut code, name, &batch.compiled)?;
                batch.units.push((name.to_owned(), code));
                batch.compiled.push(name);
            }
        }
        if ecma {
            batch.units.push((
                "EcmaSplit".into(),
                fs::read_to_string(ROOT.join("proofs/EcmaSplit.lean"))?,
            ));
        }
        batch.build(work)
    }
}

pub(crate) fn dependencies(text: &str) -> impl Iterator<Item = &str> {
    text.trim_start()
        .lines()
        .take_while(|l| l.starts_with("import "))
        .filter_map(|l| l.strip_prefix("import "))
        .filter(|s| *s != "Std")
}

/// Root names come only from the local registry. Fail if the order no longer
/// resolves an import, including cycles or new transitive dependencies.
pub(crate) fn closure(
    ordered: impl DoubleEndedIterator<Item = &'static str>,
    mut needed: std::collections::BTreeSet<String>,
) -> Result<Vec<&'static str>> {
    let mut picked = Vec::new();
    for name in ordered.rev() {
        if needed.remove(name) {
            let source = fs::read_to_string(ROOT.join(format!("proofs/{name}.lean")))?;
            needed.extend(dependencies(&source).map(str::to_owned));
            picked.push(name);
        }
    }
    if !needed.is_empty() || picked.is_empty() {
        return Err(format!("incomplete Lean module closure: {needed:?}").into());
    }
    picked.reverse();
    Ok(picked)
}

fn readers() -> impl DoubleEndedIterator<Item = &'static str> {
    MODELS
        .iter()
        .chain(super::TYPE_MODELS)
        .chain(ECMA_MODELS)
        .chain(EFFECT_MODELS)
        .chain(OBJECT_MODELS)
        .chain(super::ASYNC_MODELS)
        .copied()
}

pub(super) fn operation(mode: Model, root: &'static str) -> Result<String> {
    match mode {
        Model::Standalone => sources(mode, &closure(readers(), [root.to_owned()].into())?),
        Model::FreshModules => Ok(format!("import {root}\n")),
        Model::Batch => Ok(String::from("import HarnessReaders\n")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_only_models_avoid_the_ecma_machine() -> Result<()> {
        assert_eq!(
            dependencies("\n  import TypeLevel\n").collect::<Vec<_>>(),
            ["TypeLevel"]
        );
        for root in [
            "GenericFunctionRead",
            "GenericPairRead",
            "GenericModuleRead",
            "GenericCallTrace",
            "VarianceProgram",
            "TypeLevel",
        ] {
            let modules = closure(readers(), [root.to_owned()].into())?;
            assert!(modules.contains(&root));
            assert!(
                !modules
                    .iter()
                    .any(|m| m.starts_with("Ecma") || m.starts_with("Effect")),
                "{root} loads a runtime"
            );
        }
        for root in [
            "GenericFunctionMachine",
            "GenericPairMachine",
            "GenericModuleMachine",
            "GenericCallTraceMachine",
        ] {
            let execution = closure(readers(), [root.to_owned()].into())?;
            assert!(
                execution.contains(&"EcmaPurity") && execution.contains(&"EcmaEvaluate"),
                "{root} missing the runtime"
            );
        }
        Ok(())
    }

    #[test]
    fn staged_units_check_dependencies_before_any_lean_job() -> Result<()> {
        let mut staged = Batch::new();
        staged.extend("Core", &["Outcome"])?;
        assert_eq!(staged.units.len(), 1);
        let body = staged.units[0].1.clone();
        assert!(body.starts_with("import Std\n"));
        assert!(body.contains("-- Outcome.lean"));
        staged.extend("Second", &["Outcome", "Division"])?;
        assert_eq!(staged.units[0].1, body);
        assert!(staged.units[1].1.starts_with("import Core\n"));
        assert!(!staged.units[1].1.contains("-- Outcome.lean"));
        assert!(Batch::new().extend("Invalid", &["Division"]).is_err());
        Ok(())
    }

    #[test]
    fn standalone_certificates_include_exported_client_lemmas() -> Result<()> {
        for (root, required) in [
            (STATE, &["EffectTraces", "EffectUpdate"][..]),
            (HEAP, &["ObjectTransfer", "EffectHeapRead"][..]),
        ] {
            let modules = closure(readers(), [root.to_owned()].into())?;
            for name in required {
                assert!(modules.contains(name), "{name} missing from {root}");
            }
            assert!(!modules
                .iter()
                .any(|name| name.ends_with("Search") && name.starts_with("Effect")));
        }
        Ok(())
    }

    #[test]
    fn standalone_and_batch_search_use_resolvable_dependencies() -> Result<()> {
        use crate::proof::{runtime, search, Evidence};
        let independent = probe_preamble(Model::Standalone, false)?;
        for module in ["IndexLoop", "WhileLoop", "FirstLoop", "FoldTransform"] {
            assert!(
                independent.contains(&format!("-- {module}.lean\n")),
                "{module}"
            );
        }
        let mut code = String::new();
        search::support(&mut code, Model::Standalone)?;
        runtime::probe(&mut code, Evidence::JavaScript(""), Model::Standalone)?;
        assert!(code.contains("-- Search.lean"));
        assert!(code.contains("-- EcmaSearch.lean"));
        assert!(!code.lines().any(|line| line.starts_with("import ")));
        let mut imports = String::new();
        search::support(&mut imports, Model::Batch)?;
        runtime::probe(&mut imports, Evidence::JavaScript(""), Model::Batch)?;
        assert_eq!(
            dependencies(&imports).collect::<Vec<_>>(),
            ["EcmaSearch", "Search"]
        );
        assert!(append(&mut String::new(), "EcmaSearch", &[]).is_err());
        Ok(())
    }
}
