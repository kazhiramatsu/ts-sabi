use super::*;
use program::stateful;
use proof::operations::Feature;
use std::ffi::OsString;

const UPDATE: &str = include_str!("../../../../proofs/state/update.ts");
const TRANSFER: &str = include_str!("../../../../proofs/objects/transfer.ts");

#[test]
fn lean_checks_are_single_threaded_independently_of_the_host() {
    let work = Path::new("single-thread-test");
    let command = lean_command(work);
    assert_eq!(command.get_args().filter(|arg| *arg == "-j1").count(), 1);
    assert!(command
        .get_envs()
        .any(|(key, value)| key == "LEAN_NUM_THREADS" && value.is_some_and(|value| value == "1")));
}

#[test]
fn state_preflight_checks_lexical_identity_before_emission() -> Result<()> {
    let info = stateful::inspect(UPDATE)?;
    assert_eq!(info.cells, ["a", "b"]);
    assert_eq!(
        info.functions,
        [("update", 1), ("update_ensures", 6), ("update_throws", 5)]
    );
    for text in [
        format!("// @ts-nocheck\n{UPDATE}"),
        format!("/// <reference path=\"other.ts\"/>\n{UPDATE}"),
        format!("import './user';\n{UPDATE}"),
        format!("{UPDATE}\nlet later = 1n;"),
        UPDATE.replace("let a:", "export let a:"),
        UPDATE.replace("let a:", "const a:"),
        UPDATE.replace("let a: bigint = 0n;", "let a: number = 0;"),
        UPDATE.replace("let a: bigint = 0n;", "let a = run();"),
        UPDATE.replace("let b:", "let a:"),
        UPDATE.replace("let b:", "let update:"),
        UPDATE.replace("update(x:", "update(a:"),
        UPDATE.replace("update(x:", "update(x?:"),
        UPDATE.replace("update(x:", "update(x: bigint, x:"),
        UPDATE.replace("update(x: bigint)", "update(...x: bigint[])"),
        UPDATE.replace("update(x: bigint)", "update(x: bigint = 0n)"),
        UPDATE.replace("update(x: bigint): bigint", "update(x: bigint): boolean"),
        UPDATE.replace("update(x:", "update<T>(x:"),
        UPDATE.replace("function update(x:", "async function update(x:"),
        UPDATE.replace("function update(x:", "function* update(x:"),
    ] {
        assert!(stateful::inspect(&text).is_err(), "{text}");
    }
    Ok(())
}

#[test]
fn heap_preflight_requires_an_export_with_matching_contract() -> Result<()> {
    assert_eq!(stateful::inspect_heap(TRANSFER)?, "transfer");
    for text in [
        TRANSFER.replace("interface Cell", "interface Cash"),
        TRANSFER.replace("interface Cell", "export interface Cell"),
        TRANSFER.replace("interface Cell", "interface Cell extends Object"),
        TRANSFER.replace("export function transfer", "function transfer"),
        TRANSFER.replace(
            "function transfer_ensures",
            "export function transfer_ensures",
        ),
        TRANSFER.replace("transfer_ensures", "other_ensures"),
        TRANSFER.replace("same: boolean,", ""),
        TRANSFER.replace("right: Cell,", ""),
        format!("{TRANSFER}\nfunction other() {{}}"),
    ] {
        assert!(stateful::inspect_heap(&text).is_err(), "{text}");
    }
    Ok(())
}

#[test]
fn operation_modes_reject_extra_declarations_and_modifiers() -> Result<()> {
    let samples = [
        (Feature::Generator, "async/generator", "stream"),
        (Feature::Yields, "async/yields", "values"),
        (Feature::AsyncYields, "async/asyncYields", "values"),
        (Feature::AsyncYields, "async/asyncYieldsBroken", "values"),
        (Feature::Yields, "async/yieldsBroken", "values"),
        (Feature::Collections, "objects/collection", "collect"),
        (Feature::CollectionSpec, "objects/keys", "keys"),
        (Feature::CollectionSpec, "objects/values", "values"),
        (Feature::CollectionSpec, "objects/entries", "entries"),
        (Feature::CollectionSpec, "objects/ownKeys", "ownKeys"),
        (
            Feature::CollectionSpec,
            "objects/inheritedKeys",
            "inheritedKeys",
        ),
        (Feature::CollectionSpec, "objects/spread", "copy"),
        (Feature::CollectionSpec, "objects/ownKeysFault", "fault"),
        (Feature::Delegate, "async/delegate", "relay"),
        (Feature::AsyncGenerator, "async/async-generator", "stream"),
        (Feature::ForAwait, "async/forAwait", "use"),
        (Feature::ForOf, "control/forOf", "positives"),
        (Feature::ForOf, "control/forOfProduct", "product"),
        (Feature::ForOf, "control/forOfFault", "truncated"),
        (Feature::Async, "async/await", "use"),
        (Feature::AsyncChain, "async/returnAwait", "use"),
        (Feature::AsyncChain, "async/returnBare", "use"),
        (Feature::Class, "objects/class", "adjust"),
        (Feature::Assign, "objects/assign", "copy"),
        (Feature::Define, "objects/define", "define"),
        (Feature::Delete, "objects/delete", "drop"),
        (Feature::Delete, "objects/deleteReflect", "remove"),
        (Feature::Define, "objects/defineAccessor", "accessor"),
        (Feature::ForIn, "objects/forIn", "digits"),
        (Feature::Proxy, "objects/proxy", "adjust"),
        (Feature::Prototype, "objects/prototype", "adopt,attempt"),
        (Feature::Promise, "async/then", "use"),
        (Feature::Combinator, "async/all", "use"),
        (Feature::Combinator, "async/allSettled", "use"),
        (Feature::Combinator, "async/any", "use"),
        (Feature::Combinator, "async/race", "use"),
        (Feature::Combinator, "async/raceEmpty", "use"),
        (Feature::Destructure, "objects/destructuring", "unpack"),
        (Feature::Loop, "control/for", "bounded"),
        (Feature::Enum, "objects/enumSpec", "choose"),
        (Feature::Fluent, "objects/fluentSpec", "tally"),
        (Feature::Loop, "control/switch", "dispatch"),
        (Feature::Loop, "control/catchFinally", "recover"),
        (Feature::Loop, "control/throwFault", "checked"),
        (Feature::Loop, "control/loopFault", "misplaced"),
    ];
    for (feature, path, name) in samples {
        let source = fs::read_to_string(ROOT.join(format!("proofs/{path}.ts")))?;
        assert_eq!(feature.inspect(&source)?.join(","), name);
        assert!(feature
            .inspect(&format!("// @ts-nocheck\n{source}"))
            .is_err());
        assert!(feature
            .inspect(&format!("{source}\nfunction unexpected(){{}}"))
            .is_err());
        assert!(feature
            .inspect(&source.replacen("export ", "export default ", 1))
            .is_err());
        assert!(feature.inspect(&source.replace("export ", "")).is_err());
        for (other, _, _) in samples {
            if other != feature {
                assert!(other.inspect(&source).is_err(), "{other:?} accepted {path}");
            }
        }
    }
    Ok(())
}

#[test]
fn jsx_requires_a_tsx_implementation_and_an_explicit_contract() -> Result<()> {
    let path = ROOT.join("proofs/jsx/render.tsx");
    let source = Language::Tsx.read(&path)?;
    assert_eq!(Feature::Jsx.inspect(&source)?, ["render"]);
    assert!(Language::Ts.read(&path).is_err());
    assert!(Language::Tsx.read(&ROOT.join("proofs/program.ts")).is_err());
    assert_eq!(Language::from_path(Path::new("foo.tsx.js"))?, Language::Js);
    assert!(Language::Tsx.read(Path::new("foo.tsx.js")).is_err());
    for path in ["foo.d.tsx", "foo.d.ts", "foo.jsx", "foo.mjs"] {
        assert!(Language::from_path(Path::new(path)).is_err(), "{path}");
    }
    for bad in [
        format!("// @ts-nocheck\n{source}"),
        format!("/// <reference path=\"other.ts\" />\n{source}"),
        format!("import './side-effect.js';\n{source}"),
        format!("{source}\nexport function extra() {{ return 0n; }}"),
        source.replace("render_ensures", "other_ensures"),
        source.replace("export function render", "function render"),
    ] {
        assert!(Feature::Jsx.inspect(&bad).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
fn classic_script_checks_the_js_snapshot_and_refuses_strict_or_extra_declarations() -> Result<()> {
    let path = ROOT.join("proofs/scripts/blocked.js");
    let source = Language::Js.read(&path)?;
    assert_eq!(Feature::With.inspect(&source)?, ["blocked"]);
    assert!(Language::Ts.read(&path).is_err());
    for bad in [
        format!("'use strict';\n{source}"),
        format!("// @ts-nocheck\n{source}"),
        source.replace("blocked_ensures", "another_ensures"),
        source.replace("with (box)", "if (box)"),
        source.replace("function blocked(", "export function blocked("),
        format!("{source}\nfunction extra() {{}}"),
    ] {
        assert!(Feature::With.inspect(&bad).is_err());
    }
    let args = ["--emit-js".into(), "out.js".into(), path.into()];
    assert!(verify_execution(&args, Execution::Operation(Feature::With)).is_err());
    Ok(())
}

#[test]
fn jsx_component_contracts_select_all_functions_in_order() -> Result<()> {
    let source = Language::Tsx.read(&ROOT.join("proofs/jsx/contractsUnusedBroken.tsx"))?;
    let (feature, names) = Feature::Jsx.resolve(&source)?;
    assert_eq!(feature, Feature::JsxContracts);
    assert_eq!(names, ["Score", "Shift", "render"]);
    assert!(Feature::Jsx.inspect(&source).is_err());
    assert!(Feature::JsxContracts
        .inspect(&Language::Tsx.read(&ROOT.join("proofs/jsx/components.tsx"))?)
        .is_err());
    for bad in [
        source.replace("Score_ensures", "Other_ensures"),
        source.replace("function Shift(", "export function Shift("),
        source.replace("export function render", "function render"),
        source.replace("Shift_ensures(props:", "Shift_ensures(x: bigint, props:"),
        format!("// @ts-nocheck\n{source}"),
    ] {
        assert!(Feature::Jsx.resolve(&bad).is_err());
    }
    Ok(())
}

#[test]
fn umd_contracts_cover_the_factory_and_require_a_separate_declaration() -> Result<()> {
    use proof::operations::Declaration;
    let file = ROOT.join("proofs/umd/toolkit.ts");
    let source = read_ts(&file)?;
    let decl = Declaration::read(Feature::Umd, &file, &file.with_extension("d.ts"))?;
    assert_eq!(Feature::Umd.inspect(&source)?, ["bump", "fee", "total"]);
    assert!(Declaration::read(Feature::Umd, &file, &file).is_err());
    assert!(decl.text().starts_with("export as namespace Toolkit;"));
    assert!(Feature::Umd
        .inspect(&source.replace("bump_ensures", "extra_ensures"))
        .is_err());
    assert!(Feature::Umd
        .inspect(&format!("{source}\nextra();"))
        .is_err());
    assert!(Feature::Umd
        .inspect(&format!("// @ts-nocheck\n{source}"))
        .is_err());
    let dir = tempfile::tempdir()?;
    let api = dir.path().join("api.d.ts");
    for bad in [
        decl.text().replace("export as namespace Toolkit;", ""),
        format!("// @ts-nocheck\n{}", decl.text()),
        format!("/// <reference path=\"path.ts\"/>\n{}", decl.text()),
        format!("{}\nimport './other.js';", decl.text()),
    ] {
        fs::write(&api, bad)?;
        assert!(Declaration::read(Feature::Umd, &file, &api).is_err());
    }
    Ok(())
}

#[test]
fn import_types_bind_the_sibling_and_every_function_in_order() -> Result<()> {
    use proof::operations::Declaration;
    let mode = Feature::ImportTypes;
    let dir = ROOT.join("proofs/imports");
    let path = dir.join("invoice.ts");
    let source = read_ts(&path)?;
    let decl = mode.declaration_path(&path).unwrap();
    assert_eq!(decl, dir.join("types.d.ts"));
    assert!(Declaration::read(mode, &path, &decl).is_ok());
    assert!(Declaration::read(mode, &path, &path).is_err());
    assert_eq!(mode.inspect(&source)?, ["addFee", "invoice"]);
    assert_eq!(mode.inspect(&read_ts(&dir.join("fault.ts"))?)?, ["price"]);
    assert_eq!(
        Feature::contract(&program::parse_checked(&source)?)
            .unwrap()
            .0,
        mode
    );
    for bad in [
        source.replace("./types.js", "../types.js"),
        source.replace("addFee_ensures", "other_ensures"),
        source.replace("return x +", "import('./other.js'); return x +"),
        format!("import './other.js';\n{source}"),
        format!("// @ts-nocheck\n{source}"),
        format!("{source}\nexport function extra(): bigint {{ return 1n; }}"),
    ] {
        assert!(mode.inspect(&bad).is_err(), "{bad}");
    }
    let tmp = tempfile::tempdir()?;
    let api = tmp.path().join("types.d.ts");
    for bad in [
        "export type Money = import('./other.js').Price;",
        "/// <reference path='other.ts' />\nexport type Money = bigint;",
        "// @ts-nocheck\nexport type Money = bigint;",
    ] {
        fs::write(&api, bad)?;
        assert!(Declaration::read(mode, &path, &api).is_err());
    }
    Ok(())
}

#[test]
fn import_types_check_the_original_implementation_directory() -> Result<()> {
    use proof::operations::Declaration;
    let dir = tempfile::tempdir()?;
    let api = tempfile::tempdir()?;
    let decl = api.path().join("types.d.ts");
    let entry = dir.path().join("invoice.ts");
    let read = || Declaration::read(Feature::ImportTypes, &entry, &decl);
    fs::copy(ROOT.join("proofs/imports/invoice.ts"), &entry)?;
    fs::copy(ROOT.join("proofs/imports/types.d.ts"), &decl)?;
    // Lookup starts at the implementation. An explicitly supplied API
    // may be stored separately from the snapshot it describes.
    fs::write(api.path().join("types.ts"), "")?;
    for name in [
        "types.js",
        "types.jsx",
        "types.mts",
        "types.cts",
        "types.d.js.ts",
    ] {
        fs::write(dir.path().join(name), "")?;
    }
    read()?;
    for name in ["types.ts", "types.tsx", "Types.ts", "types.TSX"] {
        let shadow = dir.path().join(name);
        fs::write(&shadow, "")?;
        let resolved = dir.path().join(name.to_ascii_lowercase()).is_file();
        assert_eq!(read().is_err(), resolved, "{name}");
        fs::remove_file(shadow)?;
    }
    let shadow = dir.path().join("types.ts");
    fs::create_dir(&shadow)?;
    read()?;
    #[cfg(unix)]
    {
        fs::remove_dir(&shadow)?;
        std::os::unix::fs::symlink(&entry, &shadow)?;
        assert!(read().is_err());
    }
    Ok(())
}

#[test]
#[ignore = "requires the release compiler and pinned TypeScript"]
fn import_types_resolution_changes_when_types_ts_is_renamed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let original = dir.path().join("types.ts");
    let renamed = dir.path().join("input.ts");
    fs::write(dir.path().join("types.d.ts"), "export type Cash = bigint;")?;
    fs::write(
        &original,
        r#"type Cash = import("./types.js").Cash;
export function fee(x: Cash): Cash { return x + 1n; }
function fee_ensures(x: Cash, r: Cash): boolean { return r === x + 1n; }"#,
    )?;
    assert!(proof::operations::Declaration::read(
        Feature::ImportTypes,
        &original,
        &dir.path().join("types.d.ts")
    )
    .is_err());
    for binary in [compiler(), ROOT.join("target/typescript7/bin/tsc")] {
        let check = tsc_for(&binary, &original, ModuleTarget::ImportTypes)?;
        assert!(!check.status.success() && output_text(check)?.contains("TS2694"));
        fs::rename(&original, &renamed)?;
        typecheck_for(&binary, &renamed, ModuleTarget::ImportTypes)?;
        fs::rename(&renamed, &original)?;
    }
    Ok(())
}

#[test]
#[ignore = "requires the release compiler"]
fn import_types_emit_only_from_the_two_captured_files() -> Result<()> {
    use proof::operations::Declaration;
    let feature = Feature::ImportTypes;
    let base = ROOT.join("proofs/imports");
    let entry = base.join("invoice.ts");
    let source = read_ts(&entry)?;
    let dir = tempfile::tempdir()?;
    let work = dir.path().canonicalize()?;
    let sibling = work.join("types.d.ts");
    fs::copy(base.join("types.d.ts"), &sibling)?;
    let decl = Declaration::read(feature, &entry, &sibling)?;
    fs::write(
        &sibling,
        decl.text().replace("Money = bigint", "Money = string"),
    )?;
    fs::write(work.join("types.ts"), "export type Count = never;")?;
    let input = work.join(Language::Ts.snapshot());
    fs::write(&input, &source)?;
    decl.check(&compiler(), &work, &source)?;
    let (_, names, js) = feature.emit(&work, &source, Some(&decl))?;
    assert_eq!(names, ["addFee", "invoice"]);
    assert!(!js.contains("types.js") && !js.contains("import"));
    let bad = Declaration::read(feature, &entry, &sibling)?;
    assert!(bad.check(&compiler(), &work, &source).is_err());
    assert!(bad.emit(&work, &source).is_err());
    fs::write(&input, format!("{source} "))?;
    assert!(decl.emit(&work, &source).is_err());
    let output = work.join("module.js");
    fs::write(&output, format!("{js} "))?;
    assert!(javascript::Target::Match(&output).check(&js).is_err());
    Ok(())
}

fn args(dest: &Path, source: &Path, cert: &Path, replay: bool) -> Vec<OsString> {
    vec![
        if replay { "--match-js" } else { "--emit-js" }.into(),
        dest.into(),
        source.into(),
        if replay { "--replay" } else { "--emit" }.into(),
        cert.into(),
    ]
}

#[test]
fn publication_paths_are_new_and_distinct() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("not-present.ts");
    let js = tmp.path().join("module.mjs");
    let cert = tmp.path().join("proof.lean");
    let run = |out: &Path| verify_execution(&args(&js, &src, out, false), Execution::State);
    assert!(run(&js).unwrap_err().to_string().contains("new JavaScript"));
    fs::write(&js, b"sentinel")?;
    assert!(run(&cert)
        .unwrap_err()
        .to_string()
        .contains("new JavaScript"));
    assert_eq!(fs::read(&js)?, b"sentinel");
    assert!(!cert.exists());
    Ok(())
}

#[test]
fn execution_emits_only_from_the_exact_snapshot() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    fs::write(tmp.path().join("input.ts"), format!("{UPDATE}\n"))?;
    assert!(javascript::emit_stateful(tmp.path(), UPDATE)
        .unwrap_err()
        .to_string()
        .contains("snapshot"));
    assert!(javascript::emit_heap(tmp.path(), TRANSFER)
        .unwrap_err()
        .to_string()
        .contains("snapshot"));
    Ok(())
}

pub(super) fn client(work: &Path, file: &str, ns: &str, count: usize) -> Result<()> {
    let cert = work.join(format!("{file}Certificate.lean"));
    let module = cert.with_extension("olean");
    lean(
        work,
        &cert,
        &[
            &format!("--root={}", work.display()),
            "-o",
            module.to_str().unwrap(),
        ],
    )?;
    let mut text = fs::read_to_string(ROOT.join(format!("proofs/examples/{file}.lean")))?;
    let names: Vec<_> = text
        .lines()
        .filter_map(|line| line.strip_prefix("theorem "))
        .map(|line| format!("Example.{ns}.{}", line.split_whitespace().next().unwrap()))
        .collect();
    assert_eq!(names.len(), count);
    for name in &names {
        text.push_str(&format!("\n#print axioms {name}\n"));
    }
    let path = work.join("ClientExample.lean");
    fs::write(&path, text)?;
    let out = lean(work, &path, &[])?;
    assert!(
        out.lines()
            .map(proof::audited_theorem)
            .eq(names.iter().map(|s| Some(s.as_str()))),
        "{out}"
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn state_history_and_heap_clients_replay_without_search() -> Result<()> {
    for (mode, path, name, ns, count, goal) in [
        (
            Execution::State,
            "state/update",
            "Stateful",
            "Stateful",
            16,
            "state_clients",
        ),
        (
            Execution::Heap,
            "objects/transfer",
            "Heap",
            "HeapTransfer",
            5,
            "heap_properties",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let work = tmp.path().canonicalize()?;
        let js = work.join("module.mjs");
        let src = ROOT.join(format!("proofs/{path}.ts"));
        let cert = work.join(format!("{name}Certificate.lean"));
        assert_eq!(
            verify_execution(&args(&js, &src, &cert, false), mode)?,
            ExitCode::SUCCESS
        );
        let text = fs::read_to_string(&cert)?;
        assert!(text.contains(&format!("#print axioms {goal}\n")));
        assert!(!text.contains("EffectSearch.lean"));
        assert_eq!(
            verify_execution(&args(&js, &src, &cert, true), mode)?,
            ExitCode::SUCCESS
        );
        fs::write(&js, b"")?;
        assert!(verify_execution(&args(&js, &src, &cert, true), mode)
            .unwrap_err()
            .to_string()
            .contains("differs"));
        client(&work, name, ns, count)?;
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn rejected_effects_and_async_contracts_never_publish_javascript() -> Result<()> {
    for (mode, path, goal) in [
        (Execution::State, "state/broken", "state_refuted"),
        (Execution::Heap, "objects/aliasBug", "heap_refuted"),
        (
            Execution::Operation(Feature::Promise),
            "async/thenBroken",
            "promise_chain_witness",
        ),
        (
            Execution::Operation(Feature::Async),
            "async/reject",
            "async_function_witness",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let js = tmp.path().join("module.mjs");
        let src = ROOT.join(format!("proofs/{path}.ts"));
        let cert = tmp.path().join("Refuted.lean");
        assert_eq!(
            verify_execution(&args(&js, &src, &cert, false), mode)?,
            ExitCode::FAILURE
        );
        assert!(!js.exists());
        let text = fs::read_to_string(&cert)?;
        assert!(text.contains(&format!("#print axioms {goal}\n")));
        if path == "async/reject" {
            assert!(text.contains("(-18446744073709551617) = some false"));
        }
    }
    Ok(())
}

#[test]
fn generic_dispatch_preserves_every_export_and_the_source_only_boundary() -> Result<()> {
    let pair = include_str!("../../../../proofs/generics/pairType.ts");
    for (mode, resolved) in [
        (Feature::Generic, Feature::GenericPair),
        (Feature::GenericType, Feature::GenericPairType),
    ] {
        let (actual, names) = mode.resolve(pair)?;
        assert_eq!(actual, resolved);
        assert_eq!(names, ["recover", "prefer"]);
    }
    assert_eq!(
        Feature::type_contract(pair)?,
        Feature::GenericType.resolve(pair)?
    );
    for invalid in [
        format!("{pair}\n{pair}"),
        format!("{pair}\nexport const hidden = 0;"),
        pair.replace("x: T, y: U", "x: T"),
    ] {
        assert!(Feature::Generic.resolve(&invalid).is_err());
        assert!(Feature::type_contract(&invalid).is_err());
    }
    Ok(())
}

#[test]
fn generic_dispatch_is_selected_from_the_entire_file() -> Result<()> {
    let cases: &[(&str, Feature, Feature, &[&str])] = &[
        (
            include_str!("../../../../proofs/generics/generic.ts"),
            Feature::Generic,
            Feature::GenericType,
            &["identity", "asBig", "optional", "classify"],
        ),
        (
            include_str!("../../../../proofs/generics/pairType.ts"),
            Feature::GenericPair,
            Feature::GenericPairType,
            &["recover", "prefer"],
        ),
        (
            include_str!("../../../../proofs/generics/mixed.ts"),
            Feature::GenericModule,
            Feature::GenericModuleType,
            &["id", "coalesce", "asBig", "choose"],
        ),
        (
            include_str!("../../../../proofs/generics/mixedFault.ts"),
            Feature::GenericModule,
            Feature::GenericModuleType,
            &["swapped", "overwrite", "first", "unchanged"],
        ),
        (
            include_str!("../../../../proofs/generics/calls.ts"),
            Feature::GenericCall,
            Feature::GenericCallType,
            &["twice", "identity", "wrap", "asBig", "forwarded"],
        ),
        (
            include_str!("../../../../proofs/generics/callsFault.ts"),
            Feature::GenericCall,
            Feature::GenericCallType,
            &["through", "forged", "wrap", "broad", "keep"],
        ),
    ];
    for &(source, runtime, typed, names) in cases {
        let choice = Feature::Generic.resolve(source)?;
        assert_eq!(choice.0, runtime);
        assert_eq!(choice.1, names);
        assert_eq!(
            Feature::contract(&program::parse_checked(source)?),
            Some(choice)
        );
        assert!(!runtime.type_only());
        assert!(typed.type_only());
        let chosen = Feature::GenericType.resolve(source)?;
        assert_eq!(chosen.0, typed);
        assert_eq!(chosen.1, names);
        assert_eq!(Feature::type_contract(source)?, chosen);
        assert_eq!(runtime.inspect(source)?, names);
        assert_eq!(typed.inspect(source)?, names);
    }
    Ok(())
}

#[test]
fn generic_routing_rejects_unsupported_delegation_without_dropping_exports() -> Result<()> {
    let id = "export function id<T>(x:T):T{return x;}";
    let call = "export function wrap<T>(x:T):T{return id(x) as T;}";
    let pair = "export function two<T,U>(x:T,y:U):T{return x;}";
    for valid in [format!("{id}{call}"), format!("{call}{id}")] {
        assert_eq!(Feature::Generic.resolve(&valid)?.0, Feature::GenericCall);
        assert_eq!(Feature::type_contract(&valid)?.0, Feature::GenericCallType);
        assert!(Feature::GenericModule.inspect(&valid).is_err());
        assert!(Feature::GenericPairType.inspect(&valid).is_err());
    }
    for invalid in [
        call.to_string(),
        format!("{id}{call}{pair}"),
        format!("{id}{call}{id}"),
        format!("{id}{call} const extra = 1;"),
        format!("{pair}{id}").replace("function two", "function id"),
        format!("{pair}{id}").replace("(x:T):T", "(x:T,y:T):T"),
        format!("{pair}{id}").replace("export function id", "function id"),
        format!("{id}{call}").replace("id(x)", "wrap(x)"),
        format!("{id}{call}").replace("return x;", "return wrap(x);"),
        format!("{id}{call}").replace("id(x)", "x(x)"),
        format!("{id}{call}").replace("id(x)", "id(x,x)"),
        format!("{id}{call}").replace("id(x)", "id(y)"),
        format!("{id}{call}").replace("id(x)", "id<T>(x)"),
        format!("{id}{call}").replace("id(x)", "id?.(x)"),
    ] {
        assert!(Feature::Generic.resolve(&invalid).is_err(), "{invalid}");
        assert!(Feature::GenericType.resolve(&invalid).is_err(), "{invalid}");
        assert!(Feature::type_contract(&invalid).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
fn type_proofs_cannot_publish_or_consume_js() {
    for args in [
        vec!["--emit-js".into(), "file.js".into(), "a.ts".into()],
        vec!["--match-js".into(), "file.js".into(), "a.ts".into()],
    ] {
        for exec in [
            Execution::TypeLevel,
            Execution::Operation(Feature::GenericType),
            Execution::Operation(Feature::GenericPairType),
            Execution::Operation(Feature::GenericModuleType),
            Execution::Operation(Feature::GenericCallType),
            Execution::Operation(Feature::Variance),
        ] {
            let err = verify_execution(&args, exec).unwrap_err();
            assert!(err.to_string().contains("no JavaScript output"));
        }
    }
}

#[test]
#[ignore = "requires the release compiler and Lean"]
fn source_only_certificates_bind_all_claims_and_reject_unsupported_domains() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("input.ts");
    let cert = temp.path().join("checked.lean");
    let check = |flag: &str| {
        verify_execution(
            &[source.clone().into(), flag.into(), cert.clone().into()],
            Execution::TypeLevel,
        )
    };
    for invalid in [
        "type check_x = [any, string];",
        "type check_x<T extends string> = [T, T];",
        "type Bound = 1; type check_x<Bound extends 1|2, X extends Bound> = [X|1,1];",
        "type Bad<out T> = (x: T) => Missing;",
        r#"type Req<T> = { [P in keyof T]-?: T[P] }; type G<T> = Req<{ x?: T }>["x"]; export type check_order = [G<undefined>, never];"#,
        r#"type G<T> = Required<{ x?: T }>["x"]; export type check_order = [G<undefined>, never];"#,
    ] {
        fs::write(&source, invalid)?;
        assert!(check("--emit").is_err(), "{invalid}");
        assert!(!cert.exists());
    }
    let valid = "type check_x<T extends 1|2> = [T, T]; type check_y = [boolean, true|false];";
    fs::write(&source, valid)?;
    assert_eq!(check("--emit")?, ExitCode::SUCCESS);
    let proof = fs::read_to_string(&cert)?;
    assert!(!proof.contains("def emittedText"));
    assert!(proof.contains("#print axioms type_level_coverage\n"));
    assert!(proof.contains("type_level_file.counts = [4, 1]"));
    assert_eq!(check("--replay")?, ExitCode::SUCCESS);
    fs::write(&source, format!("{valid}\n"))?;
    assert!(check("--replay").is_err());
    Ok(())
}
