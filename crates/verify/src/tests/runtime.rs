use super::*;
use javascript::{Request, Target};
use std::ffi::OsString;

fn request(target: Target<'_>) -> Request<'_> {
    Request {
        target,
        runtime: javascript::Runtime::Ecma,
    }
}

#[test]
fn independent_rules_imply_emission_for_modules_and_projects() -> Result<()> {
    for (args, project, target) in [
        (&["--require-ecma", "file.ts"][..], false, Target::Verify),
        (
            &["--require-ecma", "--project", "file.ts"],
            true,
            Target::Verify,
        ),
        (
            &["--project", "--require-ecma", "file.ts"],
            true,
            Target::Verify,
        ),
        (
            &["--require-ecma", "--match-js", "file.js", "file.ts"],
            false,
            Target::Match(Path::new("file.js")),
        ),
        (
            &[
                "--project",
                "--require-ecma",
                "--emit-js-dir",
                "out",
                "file.ts",
            ],
            true,
            Target::Save(Path::new("out")),
        ),
    ] {
        let args: Vec<_> = args.iter().map(OsString::from).collect();
        let (actual, parsed, tail) = Request::parse(&args)?;
        assert_eq!(actual, project);
        assert_eq!(parsed, request(target));
        assert_eq!(tail, ["file.ts"]);
    }
    let path = Path::new("not-a-program.ts");
    let result = verify_module(
        path,
        None,
        None,
        Mode::AllowTranslation,
        request(Target::Verify),
    );
    assert!(result.unwrap_err().to_string().contains("direct source"));
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn emitted_project_runtime_contract_and_external_client() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let work = tmp.path().canonicalize()?;
    let src = ROOT.join("proofs/project/main.ts");
    let cert = work.join("RuntimeCertificate.lean");
    let outputs = work.join("js");
    let status = verify_project(
        &src,
        request(Target::Save(&outputs)),
        Some(&cert),
        None,
        Mode::Exact,
    )?;
    assert_eq!(status, ExitCode::SUCCESS);
    let text = fs::read_to_string(&cert)?;
    assert!(!text.contains("EcmaSearch.lean"));
    for name in [
        "read",
        "closed",
        "linked",
        "scope",
        "literals",
        "bound",
        "acyclic",
        "safe",
        "terminates",
        "interpreter",
        "evaluator",
        "unsupported",
        "matches",
        "typed",
        "each",
        "results",
        "clients",
        "exact",
        "total",
        "decision",
    ] {
        assert!(
            text.contains(&format!("#print axioms runtime_{name}\n")),
            "{name}"
        );
    }
    assert_eq!(
        verify_project(
            &src,
            request(Target::Match(&outputs)),
            None,
            Some(&cert),
            Mode::Exact
        )?,
        ExitCode::SUCCESS
    );
    execution::client(&work, "Runtime", "Runtime", 19)
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn emitted_runtime_witnesses_are_proofs_and_unsupported_is_not_a_witness() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let work = tmp.path().canonicalize()?;
    for (name, mode, goals) in [
        (
            "runtime/quality",
            Mode::Exact,
            &["runtime_ambiguous0", "runtime_post_fault1"][..],
        ),
        ("invalid", Mode::Source, &["runtime_refuted"][..]),
    ] {
        let js = work.join("module.mjs");
        let cert = work.join(format!("{}.lean", name.replace('/', "_")));
        let path = ROOT.join(format!("proofs/{name}.ts"));
        assert_eq!(
            verify_module(&path, Some(&cert), None, mode, request(Target::Save(&js)))?,
            ExitCode::FAILURE
        );
        assert!(!js.exists());
        let text = fs::read_to_string(&cert)?;
        for goal in goals {
            assert!(text.contains(&format!("#print axioms {goal}\n")));
        }
    }
    let js = work.join("unsupported.mjs");
    let cert = work.join("Unexpected.lean");
    let file = work.join("input.ts");
    fs::write(
        &file,
        "export function unsupported(x: bigint): bigint { with (x) { return 0n; } }",
    )?;
    assert!(verify_module(
        &file,
        Some(&cert),
        None,
        Mode::Source,
        request(Target::Save(&js))
    )
    .is_err());
    assert!(!js.exists() && !cert.exists());
    Ok(())
}

#[test]
fn pure_requests_always_use_both_readers() -> Result<()> {
    for args in [
        vec!["--pure", "f.ts"],
        vec!["--pure", "--project", "f.ts"],
        vec!["--project", "--pure", "f.ts"],
        vec!["--pure", "--emit-js", "f.mjs", "f.ts"],
    ] {
        let args = args.into_iter().map(OsString::from).collect::<Vec<_>>();
        let (project, request, inputs) = Request::parse(&args)?;
        assert_eq!(project, args.iter().any(|s| s == "--project"));
        assert_eq!(request.runtime, javascript::Runtime::Pure);
        assert_ne!(request.target, Target::Off);
        assert_eq!(inputs, ["f.ts"]);
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn pure_rejects_ambient_access_even_in_a_contract() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let cert = tmp.path().join("unsupported.lean");
    let js = tmp.path().join("unsupported.mjs");
    let err = verify_module(
        &ROOT.join("proofs/quoted.ts"),
        Some(&cert),
        None,
        Mode::Source,
        Request {
            target: Target::Save(&js),
            runtime: javascript::Runtime::Pure,
        },
    )
    .unwrap_err();
    assert!(err.to_string().contains("textIndex"), "{err}");
    assert!(!cert.exists() && !js.exists());
    Ok(())
}

#[test]
fn typed_text_requires_emission_and_is_separate_from_strict_isolation() -> Result<()> {
    for args in [
        vec!["--pure-text", "f.ts"],
        vec!["--project", "--pure-text", "f.ts"],
        vec!["--pure-text", "--emit-js", "f.mjs", "f.ts"],
    ] {
        let args = args.into_iter().map(OsString::from).collect::<Vec<_>>();
        let (_, request, inputs) = Request::parse(&args)?;
        assert_eq!(request.runtime, javascript::Runtime::PureText);
        assert_ne!(request.target, Target::Off);
        assert_eq!(inputs, ["f.ts"]);
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn string_reads_require_a_safe_receiver_and_an_own_property_on_every_typed_path() -> Result<()> {
    use javascript::Runtime::{Pure, PureText};
    let temp = tempfile::tempdir()?;
    let cert = temp.path().join("failed.lean");
    let js = temp.path().join("failed.mjs");
    for (name, runtime) in [
        ("pureText/length", Pure),
        ("pureText/first", Pure),
        ("pureText/guardedIndex", Pure),
        ("pureText/optionalIndex", PureText),
        ("pureText/unguardedIndex", PureText),
        ("pureText/weakIndex", PureText),
        ("pureText/unsafeGuard", PureText),
        ("pureText/unsupportedGetter", PureText),
        ("pureText/unguardedContract", PureText),
        ("unique", PureText),
    ] {
        let request = Request {
            target: Target::Save(&js),
            runtime,
        };
        let result = verify_module(
            &ROOT.join(format!("proofs/{name}.ts")),
            Some(&cert),
            None,
            Mode::Source,
            request,
        );
        assert!(result.is_err(), "{name} should be unsupported");
        assert!(!cert.exists() && !js.exists());
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn guarded_surrogate_reads_in_a_contract_have_own_property_proofs() -> Result<()> {
    // The postcondition only reaches the two indices after comparing r to 😀.
    let tmp = tempfile::tempdir()?;
    let cert = tmp.path().join("Quoted.lean");
    let js = tmp.path().join("quoted.mjs");
    let status = verify_module(
        &ROOT.join("proofs/quoted.ts"),
        Some(&cert),
        None,
        Mode::Source,
        Request {
            target: Target::Save(&js),
            runtime: javascript::Runtime::PureText,
        },
    )?;
    assert_eq!(status, ExitCode::SUCCESS);
    let text = fs::read_to_string(cert)?;
    for name in [
        "text_index",
        "text_inputs",
        "text_unchanged",
        "text_results",
    ] {
        assert!(text.contains(&format!("#print axioms {name}\n")), "{name}");
    }
    assert!(js.is_file());
    Ok(())
}
