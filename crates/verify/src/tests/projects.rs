//! Exercise project boundaries separately from the Lean certificate.
use super::*;
use project::Project;

const ID: &str = "export function id(x: bigint): bigint { return x; }
    function id_ensures(x: bigint, r: bigint): boolean { return r === x; }";
const ENTRY: &str = "export function run(x: bigint): bigint { return id(x); }
    function run_ensures(x: bigint, r: bigint): boolean { return r === x; }";
const IMPORT: &str = "import {id} from './lib.js';";

fn load_error(entry: &Path, expected: &str) {
    let error = Project::load(entry).err().expect("invalid project loaded");
    assert!(
        error.to_string().contains(expected),
        "{expected:?}: {error}"
    );
}

#[test]
fn entry_selects_the_reachable_diamond_once() -> Result<()> {
    for entry in ["main", "broken"] {
        let input = Project::load(&ROOT.join(format!("proofs/project/{entry}.ts")))?;
        assert_eq!(input.entry, entry);
        assert_eq!(
            input
                .modules
                .iter()
                .map(|m| m.name.as_str())
                .collect::<Vec<_>>(),
            ["amount", "retail", "base", entry]
        );
        let program = input.translate()?;
        assert_eq!(program.claims.len(), 4);
        assert_eq!(program.manifest.len(), 8);
        for edge in [(2, 0), (4, 0), (6, 2), (6, 4)] {
            assert!(program.edges.contains(&edge), "{edge:?}");
        }
        assert!(program.locations[&6].contains(&format!("{entry}.ts")));
    }
    Ok(())
}

#[test]
fn unicode_import_offsets_and_comments_survive_the_snapshot() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let lib = dir.path().join("lib-1.ts");
    let main = dir.path().join("main.ts");
    let value = format!("{} // no final newline", ID.replace("id", "値"));
    let prefix = "// 未使用の import {x} from './gone.js';\r\n\
        import /* ; */ { 値, } from \"./lib-1.js\";";
    let body = format!(" // 境界\r\n{}", ENTRY.replace("id(x)", "値(x)"));
    fs::write(&lib, &value)?;
    fs::write(&main, format!("{prefix}{body}"))?;
    fs::write(dir.path().join("gone.ts"), "syntax error!")?;
    let project = Project::load(&main)?;
    fs::remove_file(lib)?;
    fs::remove_file(main)?;
    assert_eq!(project.modules.len(), 2);
    assert_eq!(project.modules[1].offset, prefix.len());
    assert_eq!(project.modules[1].body(), body);
    assert_eq!(project.joined, format!("{value}\n{body}\n"));
    assert_eq!(project.translate()?.claims.len(), 2);
    Ok(())
}

#[test]
fn namespace_receivers_are_preserved_in_the_source_snapshot() -> Result<()> {
    let p = Project::load(&ROOT.join("proofs/project/qualifiedChain.ts"))?;
    assert_eq!(p.modules.len(), 3);
    assert!(p.modules[1]
        .text
        .contains("prices.addTax(prices.discount(prices.addTax(x)))"));
    assert!(p.modules[2]
        .text
        .contains("invoice.total(invoice.total(x))"));
    assert!(p.joined.contains("addTax(discount(addTax(x)))"));
    assert!(p.joined.contains("total(total(x))"));
    assert_eq!(p.translate()?.claims.len(), 4);
    Ok(())
}

#[test]
fn namespace_calls_cannot_rebind_or_expose_the_module_object() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(dir.path().join("lib.ts"), ID)?;
    let clause = "import * as ns from './lib.js';";
    for expr in [
        "ns",
        "ns.id",
        "ns.id.call(null, x)",
        "ns['id'](x)",
        "ns?.id(x)",
        "ns.id?.(x)",
        "ns.id(x) + id(x)",
        "obj.ns.id(x)",
        "ns.id(x) + ns.id",
        "ns.id(x) + ns",
        "ns.id(x) + 'ns.id'",
        "ns.unknown(x)",
        "(ns.id)(x)",
    ] {
        fs::write(&main, format!("{clause}\n{}", ENTRY.replace("id(x)", expr)))?;
        assert!(Project::load(&main).is_err(), "{expr}");
    }
    for code in [
        "function run(id: bigint): bigint { return ns.id(id); }",
        "function run(ns: bigint): bigint { return ns.id(ns); }",
    ] {
        fs::write(&main, format!("{clause}\n{code}\nfunction run_ensures(x: bigint, r: bigint): boolean {{ return x === r; }}"))?;
        assert!(Project::load(&main).is_err(), "{code}");
    }
    fs::write(
        &main,
        format!("{clause}\n{}", ENTRY.replace("id(x)", "ns.id(ns.id(x))")),
    )?;
    let p = Project::load(&main)?;
    assert!(p.joined.contains("id(id(x))"));
    assert_eq!(p.translate()?.claims.len(), 2);
    Ok(())
}

#[test]
fn imports_require_used_namespace_calls_or_explicit_named_values_at_the_start() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(dir.path().join("lib.ts"), ID)?;
    for clause in [
        "import './lib.js';",
        "import {} from './lib.js';",
        "import id from './lib.js';",
        "import * as ns from './lib.js';",
        "import type {id} from './lib.js';",
        "import {type id} from './lib.js';",
        "import {id as other} from './lib.js';",
        "import {id} from './lib.js' with {type:'json'};",
        "import {id} from './lib.js' // missing semicolon",
        "export {id} from './lib.js';",
        "type T = bigint; import {id} from './lib.js';",
        "import {id from './lib.js';",
    ] {
        fs::write(&main, format!("{clause}\n{ENTRY}"))?;
        assert!(Project::load(&main).is_err(), "{clause}");
    }
    fs::write(&main, format!("{ENTRY}\n{IMPORT}"))?;
    assert!(Project::load(&main).is_err());
    fs::write(&main, format!("{IMPORT}\n{IMPORT}\n{ENTRY}"))?;
    load_error(&main, "duplicate import id");
    Ok(())
}

#[test]
fn specifiers_only_select_unescaped_sibling_names() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(dir.path().join("lib.ts"), ID)?;
    for path in [
        "../lib.js",
        "./dir/lib.js",
        "./../lib.js",
        "./lib.ts",
        "./lib",
        "lib.js",
        "https://example.org/lib.js",
        "./.js",
        "./-lib.js",
        "./lib.d.js",
        "./lib.js?x",
        r"./\u006cib.js",
        r".\x2flib.js",
        r"./lib\u002ejs",
        r"./lib\\id.js",
    ] {
        fs::write(&main, format!("import {{id}} from '{path}';\n{ENTRY}"))?;
        // An ENOENT for a disallowed path would not demonstrate rejection
        // at the specifier boundary.
        load_error(&main, "main.ts:");
    }
    for path in ["lib.d.ts", "lib.js", "-lib.ts", "lib.test.ts"] {
        load_error(&dir.path().join(path), "expected a module");
    }
    Ok(())
}

#[test]
fn dependency_files_must_exist_and_be_regular() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let lib = dir.path().join("lib.ts");
    let main = dir.path().join("main.ts");
    load_error(&main, "main.ts:");
    fs::write(&main, format!("{IMPORT}\n{ENTRY}"))?;
    load_error(&main, "lib.ts:");
    fs::create_dir(&lib)?;
    load_error(&main, "regular TypeScript file");
    #[cfg(unix)]
    {
        fs::remove_dir(&lib)?;
        let real = dir.path().join("real.ts");
        fs::write(&real, ID)?;
        std::os::unix::fs::symlink(real, &lib)?;
        load_error(&main, "regular TypeScript file");
        load_error(&lib, "regular TypeScript file");
    }
    Ok(())
}

#[test]
fn cycles_are_rejected_before_joining() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(&main, format!("import {{run}} from './main.js';\n{ENTRY}"))?;
    load_error(&main, "cyclic import");
    fs::write(&main, format!("{IMPORT}\n{ENTRY}"))?;
    fs::write(
        dir.path().join("lib.ts"),
        format!("import {{run}} from './main.js';\n{ID}"),
    )?;
    load_error(&main, "cyclic import");
    Ok(())
}

#[test]
fn dependencies_cannot_suppress_checks_or_supply_partial_contracts() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    let lib = dir.path().join("lib.ts");
    fs::write(&main, format!("{IMPORT}\n{ENTRY}"))?;
    for bad in [
        format!("// @ts-nocheck\n{ID}"),
        format!("// @ts-ignore\n{ID}"),
        format!("/// <reference path=\"../other.ts\" />\n{ID}"),
        "function id(".into(),
        "type Empty = bigint;".into(),
        format!("{ID}\nrun(1n);"),
    ] {
        fs::write(&lib, bad)?;
        load_error(&main, "lib.ts:");
    }
    let (body, spec) = ID.split_once('\n').unwrap();
    fs::write(&lib, body)?;
    fs::write(&main, format!("{IMPORT}\n{spec}\n{ENTRY}"))?;
    // The joined program would have the missing specification.
    program::translate(&format!("{ID}\n{ENTRY}"))?;
    load_error(&main, "missing local declaration id_ensures");
    Ok(())
}

#[test]
fn joined_names_remain_distinct_from_types_and_builtins() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    let lib = dir.path().join("lib.ts");
    fs::write(&lib, ID)?;
    for duplicate in ["type id = bigint;", ID] {
        fs::write(&main, format!("{IMPORT}\n{duplicate}\n{ENTRY}"))?;
        load_error(&main, "duplicate name");
    }
    fs::write(&main, format!("{IMPORT}\n{ENTRY}"))?;
    for name in [
        "undefined",
        "BigInt",
        "Number",
        "Boolean",
        "Object",
        "Math",
        "Infinity",
        "NaN",
        "Array",
        "String",
    ] {
        fs::write(&lib, format!("{ID}\n{}", ID.replace("id", name)))?;
        load_error(&main, "cannot shadow");
    }
    for private in [
        ID.replace("export ", ""),
        format!("export type id = bigint;\n{}", ID.replace("id", "other")),
    ] {
        fs::write(&lib, private)?;
        load_error(&main, "does not export the value id");
    }
    Ok(())
}

#[test]
fn visibility_is_checked_for_bodies_and_callbacks() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    let lib = format!("{ID}\n{}", ID.replace("id", "helper"));
    fs::write(dir.path().join("lib.ts"), lib)?;
    for source in [
        ENTRY.replace("return id(x)", "return helper(x)"),
        "function map(xs: readonly bigint[]): readonly bigint[] { return xs.map(helper); }
         function map_ensures(xs: readonly bigint[], ys: readonly bigint[]): boolean {
            return xs.length === ys.length;
         }"
        .into(),
    ] {
        fs::write(&main, format!("{IMPORT}\n{source}"))?;
        let project = Project::load(&main)?;
        program::translate(&project.joined)?;
        let err = project.translate().err().expect("missing import accepted");
        assert!(err.to_string().contains("without a direct import"), "{err}");
        fs::write(
            &main,
            format!("import {{id,helper}} from './lib.js';\n{source}"),
        )?;
        Project::load(&main)?.translate()?;
    }
    Ok(())
}

#[test]
fn dependencies_do_not_give_contracts_access_to_implementations() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(dir.path().join("lib.ts"), ID)?;
    fs::write(
        &main,
        format!("{IMPORT}\n{}", ENTRY.replace("r === x", "r === id(x)")),
    )?;
    let error = Project::load(&main)?
        .translate()
        .err()
        .expect("contract called an implementation");
    assert!(
        error.to_string().contains("contracts must be independent"),
        "{error}"
    );
    Ok(())
}

#[test]
fn a_transitive_guard_requires_its_own_import() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    let guard = "export const isBig = (x: bigint | string): x is bigint => typeof x === 'bigint';";
    let import = "import {isBig} from './guard.js';";
    let body = "export function size(x: bigint | string): bigint {
            return isBig(x) ? x : BigInt(x.length);
        }
        function size_ensures(x: bigint | string, r: bigint): boolean {
            return r === (typeof x === 'bigint' ? x : BigInt(x.length));
        }";
    fs::write(dir.path().join("guard.ts"), guard)?;
    fs::write(dir.path().join("lib.ts"), format!("{import}\n{ID}"))?;
    fs::write(&main, format!("{IMPORT}\n{body}"))?;
    let error = Project::load(&main)?
        .translate()
        .err()
        .expect("unguarded access to a transitive dependency");
    assert!(
        error.to_string().contains("isBig without a direct import"),
        "{error}"
    );
    fs::write(&main, format!("{IMPORT}\n{import}\n{body}"))?;
    let project = Project::load(&main)?;
    assert_eq!(project.modules.len(), 3);
    assert_eq!(project.translate()?.claims.len(), 3);
    Ok(())
}

#[test]
#[ignore = "requires release tsc-rs CLI"]
fn a_dependency_type_alias_is_not_in_scope_in_the_entry() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(
        dir.path().join("lib.ts"),
        format!("type Local = bigint;\n{ID}"),
    )?;
    fs::write(
        &main,
        format!("{IMPORT}\n{}", ENTRY.replace("bigint", "Local")),
    )?;
    let project = Project::load(&main)?;
    program::translate(&project.joined)?;
    let work = tempfile::tempdir()?;
    let error = project
        .check(&work.path().canonicalize()?)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("TS2304") && error.contains("Local"),
        "{error}"
    );
    Ok(())
}

#[test]
fn local_type_binders_do_not_leak_to_other_branches_or_files() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(
        dir.path().join("lib.ts"),
        format!("type U = bigint; type K = string;\n{ID}"),
    )?;
    let prefix =
        "type Row = { x: bigint }; type Extract<T> = T extends readonly (infer U)[] ? U : never;";
    let good = format!("{IMPORT}\n{prefix} type Copy = {{ [K in keyof Row]: Row[K] }};\n{ENTRY}");
    fs::write(&main, &good)?;
    Project::load(&main)?.translate()?;
    for (bad, missing) in [
        (good.replace(": never;", ": U;"), "U"),
        (good.replace("keyof Row", "K"), "K"),
        (
            good.replace("type Row =", "type Outside = K; type Row ="),
            "K",
        ),
    ] {
        fs::write(&main, bad)?;
        let error = Project::load(&main)?
            .translate()
            .err()
            .expect("free type was captured")
            .to_string();
        assert!(
            error.contains(&format!("type {missing} is not a local alias")),
            "{error}"
        );
    }
    Ok(())
}

#[test]
fn javascript_directory_options_require_project_mode() -> Result<()> {
    use javascript::Target;
    use std::ffi::OsString;
    let args = |items: &[&str]| items.iter().map(OsString::from).collect::<Vec<_>>();
    let dir = Path::new("dist");
    for (flags, expected) in [
        (vec!["--project"], Target::Off),
        (vec!["--require-js", "--project"], Target::Verify),
        (vec!["--project", "--require-js"], Target::Verify),
        (
            vec!["--project", "--emit-js-dir", "dist"],
            Target::Save(dir),
        ),
        (
            vec!["--match-js-dir", "dist", "--project"],
            Target::Match(dir),
        ),
    ] {
        let mut values = args(&flags);
        values.push("entry.ts".into());
        let (project, target, rest) = Target::options(&values)?;
        assert!(project);
        assert_eq!(target, expected);
        assert_eq!(rest, ["entry.ts"]);
    }
    for bad in [
        vec!["--emit-js-dir", "dist", "entry.ts"],
        vec!["--match-js-dir", "dist"],
        vec!["--project", "--match-js", "one.js", "entry.ts"],
        vec!["--emit-js", "one.js", "--project", "entry.ts"],
        vec!["--project", "--emit-js-dir", "", "entry.ts"],
    ] {
        assert!(Target::options(&args(&bad)).is_err(), "{bad:?}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn project_certificate_replay_and_external_client() -> Result<()> {
    use javascript::Target;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let src = work.join("main.ts");
    for name in ["main.ts", "retail.ts", "base.ts", "amount.ts"] {
        fs::copy(ROOT.join("proofs/project").join(name), work.join(name))?;
    }
    let cert = work.join("ProjectCertificate.lean");
    let js = work.join("verified");
    assert_eq!(
        verify_project(&src, Target::Save(&js), Some(&cert), None, Mode::Exact)?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    for name in [
        "project_checked",
        "project_visible",
        "project_typed",
        "project_decision",
        "project_emission",
        "project_each",
        "project_implementation",
        "emitted_typed",
        "emitted_visible",
        "emitted_public_exact",
        "emitted_decision",
    ] {
        assert!(text.contains(&format!("#print axioms {name}\n")), "{name}");
    }
    assert_eq!(
        verify_project(&src, Target::Match(&js), None, Some(&cert), Mode::Exact)?,
        ExitCode::SUCCESS
    );
    let dep = js.join("amount.js");
    let original = fs::read(&dep)?;
    fs::write(&dep, b"export function magnitude() { return 0n; }")?;
    assert!(verify_project(&src, Target::Match(&js), None, Some(&cert), Mode::Exact).is_err());
    fs::write(&dep, original)?;
    // A comment-only change leaves emitted JS intact but invalidates the
    // certificate, which records every input module, including shared leaves.
    let source = work.join("amount.ts");
    let changed = format!("{}\n// changed\n", fs::read_to_string(&source)?);
    fs::write(&source, changed)?;
    let mismatch =
        verify_project(&src, Target::Match(&js), None, Some(&cert), Mode::Exact).unwrap_err();
    assert!(
        mismatch.to_string().contains("certificate differs"),
        "{mismatch}"
    );
    let module = work.join("ProjectCertificate.olean");
    lean(
        &work,
        &cert,
        &[
            &format!("--root={}", work.display()),
            "-o",
            module.to_str().unwrap(),
        ],
    )?;
    let mut example = fs::read_to_string(ROOT.join("proofs/examples/Project.lean"))?;
    let names = [
        "named",
        "typed",
        "accepts",
        "trace",
        "exposed_iff",
        "fee",
        "reject",
        "magnitude",
        "retail",
        "fee_step",
        "reject_after_fee",
        "fees",
    ]
    .map(|name| format!("Example.Fee.{name}"));
    for name in &names {
        example.push_str(&format!("\n#print axioms {name}\n"));
    }
    let path = work.join("UseProject.lean");
    fs::write(&path, example)?;
    let output = lean(&work, &path, &[])?;
    assert!(
        output
            .lines()
            .map(proof::audited_theorem)
            .eq(names.iter().map(|s| Some(s.as_str()))),
        "{output}"
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn refuted_project_does_not_publish_javascript() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let js = temp.path().join("out");
    let cert = temp.path().join("Counterexample.lean");
    let src = ROOT.join("proofs/project/broken.ts");
    assert_eq!(
        verify_project(
            &src,
            javascript::Target::Save(&js),
            Some(&cert),
            None,
            Mode::Source
        )?,
        ExitCode::FAILURE
    );
    assert!(!js.exists());
    let text = fs::read_to_string(&cert)?;
    for name in ["project_refuted", "emitted_refuted"] {
        assert!(text.contains(&format!("#print axioms {name}\n")));
    }
    Ok(())
}

#[test]
fn foreign_aliases_cannot_capture_global_type_names() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(
        dir.path().join("lib.ts"),
        format!("type Date = bigint;\n{ID}"),
    )?;
    for body in [
        ENTRY.replace("bigint", "Date").replace("id(x)", "x"),
        ENTRY.replace("return id(x);", "const y: Date = x; return y;"),
        format!("type Local = Date;\n{}", ENTRY.replace("bigint", "Local")),
    ] {
        fs::write(&main, format!("{IMPORT}\n{body}"))?;
        let project = Project::load(&main)?;
        let error = project.translate().err().expect("nonlocal Date accepted");
        assert!(
            error
                .to_string()
                .contains("main.ts: type Date is not a local alias"),
            "{error}"
        );
    }
    Ok(())
}

#[test]
fn type_parameters_only_bind_in_their_own_declaration() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(dir.path().join("lib.ts"), format!("type T = string;\n{ID}"))?;
    let local = format!(
        "{IMPORT}\ntype Keep<T> = T;\n{}",
        ENTRY.replace("bigint", "Keep<bigint>")
    );
    fs::write(&main, &local)?;
    Project::load(&main)?.translate()?;
    fs::write(&main, local.replace("Keep<bigint>", "T"))?;
    let err = Project::load(&main)?
        .translate()
        .err()
        .expect("nonlocal formal accepted");
    assert!(
        err.to_string().contains("type T is not a local alias"),
        "{err}"
    );
    Ok(())
}

#[test]
fn type_queries_resolve_only_module_local_functions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let main = dir.path().join("main.ts");
    fs::write(
        dir.path().join("lib.ts"),
        format!(
            "{}\n{ID}",
            ID.replace("export ", "").replace("id", "hidden")
        ),
    )?;
    fs::write(
        &main,
        format!("{IMPORT}\ntype Local = typeof run;\n{ENTRY}"),
    )?;
    Project::load(&main)?.translate()?;
    fs::write(
        &main,
        format!("{IMPORT}\ntype Captured = typeof hidden;\n{ENTRY}"),
    )?;
    load_error(&main, "typeof hidden needs a local function");
    Ok(())
}
