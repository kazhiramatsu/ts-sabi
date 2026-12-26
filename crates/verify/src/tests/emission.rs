use super::*;
use javascript::Target;
use std::ffi::OsString;

#[test]
fn emitted_module_options_are_explicit() -> Result<()> {
    let args = |items: &[&str]| items.iter().map(OsString::from).collect::<Vec<_>>();
    let path = Path::new("certified.mjs");
    for (flags, expected) in [
        (vec!["input.ts"], Target::Off),
        (vec!["--require-js", "input.ts"], Target::Verify),
        (
            vec!["--match-js", "certified.mjs", "input.ts"],
            Target::Match(path),
        ),
        (
            vec!["--emit-js", "certified.mjs", "input.ts"],
            Target::Save(path),
        ),
    ] {
        let values = args(&flags);
        let (target, tail) = Target::parse(&values)?;
        assert_eq!(target, expected);
        assert_eq!(tail, ["input.ts"]);
    }
    for bad in [
        vec!["--emit-js"],
        vec!["--match-js", "program.ts"],
        vec!["--emit-js", "out.lean"],
    ] {
        assert!(Target::parse(&args(&bad)).is_err());
    }
    let error = verify_module(
        Path::new("missing.ts"),
        None,
        None,
        Mode::AllowTranslation,
        Target::Verify,
    )
    .unwrap_err()
    .to_string();
    assert!(
        error.contains("requires direct source verification"),
        "{error}"
    );
    Ok(())
}

#[test]
fn interface_contains_only_exported_value_bindings() -> Result<()> {
    let program = program::translate(
        "export type Amount = bigint;
         export function next(x: Amount): Amount {return x + 1n;}
         function next_ensures(x: Amount,y: Amount): boolean {return x + 1n === y;}
         const id = (x: Amount): Amount => x;
         export const id_ensures = (x: Amount,r: Amount): boolean => r === x;",
    )?;
    assert_eq!(
        program
            .exports
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["id_ensures", "next"]
    );
    Ok(())
}

#[test]
fn javascript_destination_does_not_overwrite() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let output = dir.path().join("output.js");
    let target = Target::Save(&output);
    target.save("exact bytes\n")?;
    assert!(target.save("replacement").is_err());
    assert_eq!(fs::read_to_string(&output)?, "exact bytes\n");
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn emitted_module_replay_and_external_client() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let src = ROOT.join("proofs/unique.ts");
    let cert = work.join("EmittedCertificate.lean");
    let js = work.join("output.mjs");
    assert_eq!(
        verify_module(&src, Some(&cert), None, Mode::Exact, Target::Save(&js))?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    assert!(text.contains("def emittedText : List Nat := List.flatten"));
    for name in [
        "bindings",
        "library",
        "agrees",
        "invocation",
        "verdict",
        "typed",
        "exact",
        "callable",
        "decision",
        "clients",
        "public",
        "public_exact",
        "property",
    ] {
        assert!(
            text.contains(&format!("#print axioms javascript_{name}\n")),
            "{name}"
        );
    }
    assert_eq!(
        verify_module(&src, None, Some(&cert), Mode::Exact, Target::Match(&js))?,
        ExitCode::SUCCESS
    );
    let content = fs::read_to_string(&js)?;
    fs::write(&js, format!("{content}\n"))?;
    let mismatch =
        verify_module(&src, None, Some(&cert), Mode::Exact, Target::Match(&js)).unwrap_err();
    assert!(mismatch
        .to_string()
        .contains("differs from the freshly emitted module"));
    let module = work.join("EmittedCertificate.olean");
    lean(
        &work,
        &cert,
        &[
            &format!("--root={}", work.display()),
            "-o",
            module.to_str().unwrap(),
        ],
    )?;
    let mut example = fs::read_to_string(ROOT.join("proofs/examples/Emitted.lean"))?;
    let names = ["named", "reply", "rule", "visible", "result"]
        .map(|name| format!("Example.Emitted.{name}"));
    for name in &names {
        example.push_str(&format!("\n#print axioms {name}\n"));
    }
    let path = work.join("UseEmitted.lean");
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
fn refuted_module_keeps_the_counterexample_and_is_not_published() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let ts = dir.path().join("bug.ts");
    let cert = dir.path().join("Bug.lean");
    let js = dir.path().join("output.js");
    fs::write(
        &ts,
        "export function f(x: bigint): bigint {return x;}
        function f_ensures(x: bigint,r: bigint): boolean {return r !== x;}",
    )?;
    assert_eq!(
        verify_module(&ts, Some(&cert), None, Mode::Source, Target::Save(&js))?,
        ExitCode::FAILURE
    );
    assert!(!js.try_exists()?);
    let text = fs::read_to_string(cert)?;
    assert!(text.contains("#print axioms javascript_refuted\n"));
    assert!(text.contains("#print axioms source_cause0\n"));
    assert!(!text.contains("#print axioms javascript_typed\n"));
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn public_comparison_detects_an_export_change_on_equal_functions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let old = dir.path().join("old.ts");
    let new = dir.path().join("new.ts");
    let cert = dir.path().join("Exports.lean");
    let source = "export function id(x: bigint): bigint {return x;}
        function id_ensures(x: bigint,r: bigint): boolean {return r === x;}";
    fs::write(&old, source)?;
    fs::write(&new, source.replace("export ", ""))?;
    assert_eq!(
        compare_modules(
            proof::Relation::Equivalent,
            false,
            true,
            &old,
            &new,
            Some(&cert),
            None
        )?,
        ExitCode::FAILURE
    );
    let content = fs::read_to_string(cert)?;
    assert!(content.contains("theorem source_equivalent : Source.Equivalent"));
    assert!(content.contains("#print axioms exports_forward_missing0\n"));
    assert!(content.contains(
        "theorem javascript_public_comparison : ¬ Source.JavaScript.Versions.PublicEquivalent"
    ));
    Ok(())
}

#[test]
fn export_lists_refer_to_distinct_local_value_declarations() -> Result<()> {
    let source = include_str!("../../../../proofs/project/prices.ts");
    let exports = program::translate(source)?.exports;
    assert_eq!(
        exports.iter().map(String::as_str).collect::<Vec<_>>(),
        ["addTax", "discount"]
    );
    for bad in [
        "export { addTax, addTax };",
        "export { addTax }; export { addTax };",
        "export { missing };",
        "export { addTax as renamed };",
        "export { type addTax };",
        "export { addTax } from './other.js';",
        "export * as prices from './other.js';",
        "type Name = bigint; export { Name };",
    ] {
        assert!(
            program::translate(&source.replace("export { addTax, discount };", bad)).is_err(),
            "{bad}"
        );
    }
    assert!(
        program::translate(&source.replace("function addTax(", "export function addTax(")).is_err()
    );
    Ok(())
}
