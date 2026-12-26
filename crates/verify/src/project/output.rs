//! Preserve the import graph in the emitted ES modules. Syntax checks
//! operate on private snapshots and never load or execute a module.
use super::{import, Module, Project};
use crate::Result;
use std::collections::BTreeSet;
use std::path::Path;
use tsc_syntax::{parse_source_file, ParseOptions, ScriptKind};

#[derive(Debug)]
pub(crate) struct Output {
    pub name: String,
    pub text: String,
    /// Byte offset of the end of the import prefix, as in the TS snapshot.
    pub offset: usize,
}

fn parse(module: &Module, text: String) -> Result<Output> {
    let filename = format!("{}.js", module.name);
    let options = ParseOptions {
        script_kind: ScriptKind::Js,
        force_external_module: true,
        ..ParseOptions::default()
    };
    let file = parse_source_file(filename.as_str(), text.as_str(), options, None);
    if !file.parse_diagnostics.is_empty() {
        return Err(format!("{filename}: invalid JavaScript").into());
    }
    let a = &file.arena;
    let root = a
        .node(file.root)
        .as_source_file()
        .ok_or("missing JS source file")?;
    let statements = a
        .node_array(root.statements.ok_or("missing JS statements")?)
        .nodes;
    let mut offset = 0;
    let mut imports = Vec::new();
    let mut bodies = 0;
    let mut listed = BTreeSet::new();
    let mut direct = BTreeSet::new();
    let mut declarations = false;
    for &id in statements {
        let stmt = a.node(id);
        if stmt.as_import_declaration().is_some() {
            if declarations {
                return Err(format!("{filename}: import after a declaration").into());
            }
            imports.push(import(a, id, &text)?);
            offset = stmt.end as usize;
        } else if stmt.as_function_declaration().is_some() || stmt.as_variable_statement().is_some()
        {
            let (mods, name) = if let Some(f) = stmt.as_function_declaration() {
                (f.modifiers, f.name)
            } else {
                let var = stmt.as_variable_statement().ok_or("expected variable")?;
                let decl = var
                    .declaration_list
                    .and_then(|l| a.node(l).as_variable_declaration_list())
                    .and_then(|list| list.declarations)
                    .ok_or("missing binding list")?;
                let &[one] = a.node_array(decl).nodes else {
                    return Err("expected one closure per statement".into());
                };
                (
                    var.modifiers,
                    a.node(one).as_variable_declaration().and_then(|d| d.name),
                )
            };
            if mods.is_some_and(|items| {
                a.node_array(items)
                    .nodes
                    .iter()
                    .any(|&m| a.node(m).kind == tsc_syntax::SyntaxKind::ExportKeyword)
            }) {
                direct.insert(crate::program::ident(a, name)?);
            }
            bodies += 1;
            declarations = true;
        } else if stmt.as_export_declaration().is_some() {
            crate::program::declarations::export_list(a, id, &mut listed)?;
            declarations = true;
        } else {
            return Err(format!("{filename}: unexpected top-level statement").into());
        }
    }
    let expected = module
        .values
        .iter()
        .filter(|v| v.exported)
        .map(|v| v.name.as_str())
        .collect::<BTreeSet<_>>();
    if !direct.is_disjoint(&listed) || direct.union(&listed).copied().ne(expected) {
        return Err(format!("{filename}: emitted exports differ from TypeScript").into());
    }
    if bodies != module.values.len() || !text.is_char_boundary(offset) {
        return Err(format!("{filename}: JavaScript declaration mismatch").into());
    }
    super::access::resolve(
        a,
        &statements[imports.len()..],
        &text[offset..],
        &mut imports,
    )?;
    if imports != module.imports {
        return Err(format!("{filename}: emitted imports differ from TypeScript").into());
    }
    Ok(Output {
        name: module.name.clone(),
        text,
        offset,
    })
}

pub(crate) fn emit(project: &Project, work: &Path) -> Result<Vec<Output>> {
    let outputs = project.snapshot().emit(work)?;
    project
        .modules
        .iter()
        .zip(outputs)
        .map(|(m, output)| parse(m, output.text))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    const LIBRARY: &str = "export function add(x: bigint): bigint {return x + 1n;}
        function add_ensures(x: bigint, y: bigint): boolean {return y === x + 1n;}
        export function 値(x: bigint): bigint {return x;}
        function 値_ensures(x: bigint, y: bigint): boolean {return x === y;}";
    const MAIN: &str = "import { 値, add, } from './math.js'; // private comment
        export const step = (x: bigint): bigint => add(x);
        function step_ensures(x: bigint, y: bigint): boolean {return y === x + 1n;}";

    fn project(dir: &Path) -> Result<Project> {
        fs::write(dir.join("math.ts"), LIBRARY)?;
        fs::write(dir.join("main.ts"), MAIN)?;
        Project::load(&dir.join("main.ts"))
    }

    #[test]
    fn emitted_imports_preserve_order_and_byte_boundary() -> Result<()> {
        let module = Module::parse("main".into(), MAIN.into())?;
        let prefix = "import { 値, add } from \"./math.js\";";
        let body = "\nexport const step = (x) => add(x);\nfunction step_ensures(x,y){return y === x + 1n;}";
        let output = parse(&module, format!("{prefix}{body}"))?;
        assert_eq!(output.offset, prefix.len());
        assert_eq!(&output.text[output.offset..], body);
        let listed = body.replace("export const", "const");
        parse(&module, format!("{prefix} export {{ step }}; {listed}"))?;
        for changed in [
            format!("{prefix} export {{ step_ensures }}; {listed}"),
            format!("{prefix} export {{ hidden }}; {listed}"),
            format!("{prefix} export {{}}; {listed}"),
            format!("export {{ step }}; {prefix} {listed}"),
        ] {
            assert!(parse(&module, changed.clone()).is_err(), "{changed}");
        }
        for changed in [
            "",
            "import { add } from './math.js';",
            "import { add, 値 } from './math.js';",
            "import { 値, add } from './other.js';",
            "import { 値, add } from '../math.js';",
            "import { 値, add as other } from './math.js';",
            "import { 値 } from './math.js'; import { add } from './math.js';",
        ] {
            assert!(
                parse(&module, format!("{changed}{body}")).is_err(),
                "{changed}"
            );
        }
        for changed in [
            format!("{body}{prefix}"),
            format!("{prefix}{body} run();"),
            format!("{prefix}{body} export {{ step }};"),
            format!("{prefix}{body} export * from './other.js';"),
            format!("{prefix}{body} function extra(){{}}"),
            format!("{prefix} export {{}};"),
            format!("{prefix} function step("),
        ] {
            assert!(parse(&module, changed.clone()).is_err(), "{changed}");
        }
        Ok(())
    }

    #[test]
    fn output_set_is_exact_and_regular() -> Result<()> {
        let src = tempfile::tempdir()?;
        let project = project(src.path())?;
        let dir = tempfile::tempdir()?;
        let out = dir.path();
        fs::write(out.join("main.js"), "partial")?;
        assert!(project.snapshot().inventory(out, "js").is_err());
        fs::write(out.join("math.js"), [0xff])?;
        project.snapshot().inventory(out, "js")?;
        assert!(project.snapshot().collect(out).is_err());
        fs::write(out.join("unexpected.js"), "")?;
        assert!(project.snapshot().inventory(out, "js").is_err());
        fs::remove_file(out.join("unexpected.js"))?;
        fs::remove_file(out.join("math.js"))?;
        fs::create_dir(out.join("math.js"))?;
        assert!(project.snapshot().inventory(out, "js").is_err());
        #[cfg(unix)]
        {
            fs::remove_dir(out.join("math.js"))?;
            std::os::unix::fs::symlink(src.path().join("math.ts"), out.join("math.js"))?;
            assert!(project.snapshot().inventory(out, "js").is_err());
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires release tsc-rs CLI"]
    fn emitted_project_preserves_unused_imports_and_snapshot_order() -> Result<()> {
        let src = tempfile::tempdir()?;
        let project = project(src.path())?;
        let work = tempfile::tempdir()?;
        let dir = work.path().canonicalize()?;
        project.check(&dir)?;
        fs::write(src.path().join("math.ts"), "invalid syntax after capture")?;
        fs::write(dir.join("math.js"), "stale")?;
        let outputs = emit(&project, &dir)?;
        let [math, main] = outputs.as_slice() else {
            panic!("expected two emitted modules")
        };
        assert_eq!((&*math.name, &*main.name), ("math", "main"));
        assert_eq!(math.offset, 0);
        assert!(math.text.contains("export function add(x)"));
        assert!(main.text[..main.offset].contains('値'));
        assert!(main.text[main.offset..].contains("export const step"));
        assert!(!main.text.contains("private comment") && !main.text.contains("bigint"));
        assert_eq!(fs::read_to_string(dir.join("math.js"))?, "stale");
        Ok(())
    }
}
