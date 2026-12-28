//! CLI contracts for users collecting exit status and JSON from separate pipes.
use serde_json::Value;
use std::process::Command;

fn report(args: &[&str], code: i32) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_ts-verify"))
        .args(["--harness", "--json"])
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    let data: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(data["schema"], 1);
    assert_eq!(data["ok"], code == 0);
    if code == 2 {
        assert_eq!(data["failures"], 1);
        assert!(!data["error"].as_str().unwrap().is_empty());
        assert!(data.get("coverage").is_none());
        assert!(String::from_utf8(output.stderr)
            .unwrap()
            .contains(data["error"].as_str().unwrap()));
    }
    data
}

#[test]
fn bad_requests_and_bad_baselines_report_machine_readable_errors() {
    report(&["--syntax", "--case", "missing.ts"], 2);
    report(&["--strict"], 2);
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("bad.json");
    let name = path.to_str().unwrap();
    for contents in ["", "{}", r#"{"ok":true}"#] {
        std::fs::write(&path, contents).unwrap();
        report(&["--syntax", "--case", "valid", "--baseline", name], 2);
    }
}

#[test]
fn check_rejects_invalid_worker_counts_before_starting_lean() {
    for count in ["0", "65", "-1", "many"] {
        let out = Command::new(env!("CARGO_BIN_EXE_ts-verify"))
            .args(["--check", "--jobs", count])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8(out.stderr)
            .unwrap()
            .contains("Not verified"));
    }
}

#[test]
fn repeated_parse_does_not_claim_proofs() {
    let r = report(&["--syntax", "--case", "valid", "--repeat", "2"], 0);
    assert_eq!(r["coverage"]["cases"]["parsed"], 1);
    assert_eq!(r["coverage"]["claims"], 0);
    assert_eq!(r["performance"]["elapsed"]["n"], 2);
    assert_eq!(r["cases"].as_array().unwrap().len(), 2);
    assert!(r["performance"]["cold_build_us"].is_null());
}

#[test]
fn parallel_syntax_reports_preserve_case_order_and_counts() {
    let args = [
        "--syntax",
        "--repeat",
        "3",
        "--case",
        "project/main",
        "--case",
        "invalid",
        "--case",
        "valid",
    ];
    let serial = report(&args, 0);
    let parallel = report(&[&args[..], &["--jobs", "2"]].concat(), 0);
    for key in ["syntax", "coverage", "changed_inputs", "changed_results"] {
        assert_eq!(serial[key], parallel[key]);
    }
    assert_eq!(parallel["cohort"]["jobs"], 2);
    assert_eq!(parallel["performance"]["workers"], 2);
    assert!(
        parallel["performance"]["batch_cases_per_minute"]
            .as_f64()
            .unwrap()
            > 0.
    );
    for i in 0..9 {
        for key in ["case", "input_hash", "iteration", "outcome"] {
            assert_eq!(serial["cases"][i][key], parallel["cases"][i][key]);
        }
    }
}

#[test]
fn batch_invalid_files_keep_their_position_and_fail_closed() {
    let temp = tempfile::tempdir().unwrap();
    let files = [
        "missing.ts",
        "empty.ts",
        "noSpec.ts",
        "suppressed.ts",
        "ambient.d.ts",
    ];
    for (file, source) in [
        ("empty.ts", ""),
        (
            "noSpec.ts",
            "export function f(x: bigint): bigint { return x; }",
        ),
        ("suppressed.ts", "// @ts-nocheck\nconst x = 1;"),
        ("ambient.d.ts", "declare function f(): never;"),
    ] {
        std::fs::write(temp.path().join(file), source).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_ts-verify"))
        .current_dir(temp.path())
        .args(["--batch", "--json", "--jobs", "2"])
        .args(files)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let r: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(r["ok"], false);
    assert_eq!(r["files"]["unknown"], 5);
    assert_eq!(r["unclassified_files"], 5);
    assert_eq!(r["claims"]["total"], 0);
    assert!(r["performance"]["cold_build_us"].is_null());
    for (index, file) in files.iter().enumerate() {
        let row = &r["results"][index];
        assert_eq!(row["path"], *file);
        assert_eq!(row["status"], "unknown");
        assert!(!row["error"].as_str().unwrap().is_empty());
        assert!(row["expected_claims"].is_null());
    }
}

#[test]
fn batch_invalid_options_do_not_report_empty_success() {
    for args in [
        vec![],
        vec!["--jobs", "0", "a.ts"],
        vec!["--jobs", "65", "a.ts"],
        vec!["--require-unique", "--require-unique", "a.ts"],
        vec!["--allow-translation", "a.ts"],
        vec!["--node", "a.ts"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_ts-verify"))
            .args(["--batch", "--json"])
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(r["ok"], false);
        assert_eq!(r["command"], "batch");
        assert!(r["error"].is_string());
        assert!(r.get("claims").is_none());
    }
}
