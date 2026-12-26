//! External-tool tests. Normal workspace tests do not require elan.
use super::*;

fn compare_files(
    relation: proof::Relation,
    old: &Path,
    new: &Path,
    emit: Option<&Path>,
    replay: Option<&Path>,
) -> Result<ExitCode> {
    compare_modules(relation, false, false, old, new, emit, replay)
}

fn verify_file(
    path: &Path,
    emit: Option<&Path>,
    replay: Option<&Path>,
    mode: Mode,
) -> Result<ExitCode> {
    verify_module(path, emit, replay, mode, javascript::Target::Off)
}

fn verify(path: &Path, emit: Option<&Path>, replay: Option<&Path>) -> Result<ExitCode> {
    verify_file(path, emit, replay, Mode::Source)
}

#[test]
fn arrows_require_complete_contracts_and_deferred_execution() {
    let valid = include_str!("../../../proofs/arrows.ts");
    let program = program::translate(valid).unwrap();
    assert_eq!(program.claims.len(), 4);
    assert_eq!(program.manifest.len(), 7);
    for item in [
        "const f = (x: bigint): bigint => x;",
        "const f = magnitude(4n);",
        "const f: (x: bigint) => bigint = magnitude;",
        "const f = () => 0n, g = () => 1n;",
        "let f = (x: string): x is string => true;",
        "const f = async (x: string): x is string => true;",
        "const f = (x: string): x is string => { magnitude(0n); return true; };",
        "const f = (x: string = ''): x is string => true;",
        "const f_ensures = (x: number): boolean => true;",
        "function magnitude(): bigint { return 0n; }",
    ] {
        assert!(
            program::translate(&format!("{valid}\n{item}")).is_err(),
            "{item}"
        );
    }
}

#[test]
#[ignore = "requires Lean"]
fn coverage_detects_dropped_obligations_and_mispaired_contracts() -> Result<()> {
    let source = "
        const a = (x: bigint): bigint => x;
        function a_ensures(x: bigint, r: bigint): boolean { return true; }
        function b(x: bigint): bigint { return -x; }
        const b_ensures = (x: bigint, r: bigint): boolean => true;
    ";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for drop in [false, true] {
        let mut program = program::translate(source)?;
        if drop {
            program.claims.pop();
        } else {
            for (i, (_, claim)) in program.claims.iter_mut().enumerate() {
                let program::Obligation::Function { contract, .. } = claim else {
                    unreachable!()
                };
                *contract = [3, 1][i];
            }
        }
        let err = proof::prove(&work, &program, source)
            .err()
            .expect("coverage check should fail")
            .to_string();
        assert!(err.contains("decide") && err.contains("Covered"), "{err}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn lexical_coverage_is_bound_to_the_original_source() -> Result<()> {
    let source = "function f(x: string): x is string { return true; }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for changed in [
        format!("{source}\nconst hidden = (x: string): x is string => false;"),
        source.replace("function f", "function g"),
        "const f = (x: string): x is string => true;".to_owned(),
    ] {
        // The existing obligations, call graph and declarations still agree
        // with one another. Only the independent lexical pass sees the edit.
        let error = proof::prove(&work, &program, &changed)
            .err()
            .expect("binding list should differ")
            .to_string();
        assert!(
            error.contains("decide") && error.contains("Reflects"),
            "{error}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_predicate_cannot_be_replaced_by_another_valid_guard() -> Result<()> {
    let source = "function f(x: string | number): x is string { return typeof x === 'string'; }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for changed in [
        source.replace("string | number", "string | null"),
        source
            .replace("is string", "is number")
            .replace("'string'", "'number'"),
        source.replace("=== 'string'", "!== 'number'"),
    ] {
        // Every modified source is a correct predicate on its own. Checking
        // validity or declaration names alone would not reveal the swap.
        let error = proof::prove(&work, &program, &changed)
            .err()
            .expect("guard must match the source predicate")
            .to_string();
        assert!(
            error.contains("decide") && error.contains("Source.predicate"),
            "{error}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_interpreter_detects_swapped_operands_under_a_true_contract() -> Result<()> {
    let source = "function subtract(x: bigint, y: bigint): bigint { return x - y; }
        function subtract_ensures(a: bigint, b: bigint, r: bigint): boolean { return true; }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let changed = source.replace("x - y", "y - x");
    let err = proof::prove(&work, &program, &changed)
        .err()
        .expect("both terms satisfy the contract but are distinct functions")
        .to_string();
    assert!(err.contains("rfl") && err.contains("subtract"), "{err}");
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn independent_source_mode_proves_and_refutes_without_fallback() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let path = temp.path().join("example.ts");
    let cert = temp.path().join("proof.lean");
    let source = "function id(x: bigint): bigint { const unused = 1n; return x; }
        function id_ensures(a: bigint, r: bigint): boolean { return a === r; }";
    fs::write(&path, source)?;
    assert_eq!(
        verify_file(&path, Some(&cert), None, Mode::Source)?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    assert!(text.contains("Source.Scalar.judge sourceText declarations 0 1"));
    assert!(text.contains("theorem interpret0"));
    assert!(text.contains("theorem source_correct : Source.ProgramCorrect sourceText"));
    assert!(text.contains("#print axioms source_correct"));
    assert!(text.contains("theorem source_results"));
    assert!(text.contains("theorem range0 : Source.Scalar.Respects"));
    assert!(text.contains("theorem source_typed : Source.TypedProgram sourceText"));
    assert!(text.contains("#print axioms source_typed_results"));
    assert!(text.contains("#print axioms source_composition"));
    // Check a client proof against the generated theorem. No input value
    // or iteration bound is selected in advance.
    let chain = temp.path().join("Client.lean");
    fs::write(
        &chain,
        format!(
            "{text}\n{}",
            r#"
def identityCall : Source.Stage := ⟨0, 1, [], []⟩
theorem identity_chain (n : Nat) (x : Int) :
    let steps := (List.replicate n [identityCall]).flatten
    ∃ y, Source.Pipeline.run sourceText declarations steps (.big x) = some (.ok y) ∧
      Source.Scalar.Inputs [.big] [y] ∧
      Source.Pipeline.Post sourceText declarations steps (.big x) y := by
  have one : Source.Pipeline sourceText declarations .big [identityCall] .big :=
    .step (left := []) (right := []) (next := .big) (by decide +kernel)
      signature0.1 .nil .nil (.done _)
  exact source_composition (one.repeated n) (.big x .nil)
#print axioms identity_chain
"#
        ),
    )?;
    let output = lean(&temp.path().canonicalize()?, &chain, &[])?;
    assert_eq!(
        output.lines().last().and_then(proof::audited_theorem),
        Some("identity_chain")
    );
    fs::write(&path, source.replace("1n;", "1n / x;"))?;
    let refutation = temp.path().join("refutation.lean");
    assert_eq!(
        verify_file(&path, Some(&refutation), None, Mode::Source)?,
        ExitCode::FAILURE
    );
    let text = fs::read_to_string(refutation)?;
    assert!(text.contains("theorem source_refuted : ¬ Source.ProgramCorrect sourceText"));
    assert!(text.contains("#print axioms source_refuted"));
    assert!(!text.contains("theorem source_typed :"));
    assert!(text.contains("theorem source_cause0 : Source.Scalar.Counterexample"));
    // Model a regression where a declaration cannot be read back from
    // the source. A valid translated proof alone must not be exported.
    let incomplete = proof::Report {
        certificate: text,
        failures: 1,
        unknown: 0,
        uniqueness: None,
        totality: None,
        translated: vec!["id".into()],
        messages: vec![],
    };
    let output = temp.path().join("incomplete.lean");
    let program = program::translate(source)?;
    let error = finish(&path, Some(&output), None, true, &program, incomplete).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("independent source interpretation"),
        "{error}"
    );
    assert!(!output.exists());
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_edges_reject_an_omitted_call_or_named_callback() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for source in [
        include_str!("../../../proofs/reduce.ts"),
        include_str!("../../../proofs/arrows.ts"),
    ] {
        let mut program = program::translate(source)?;
        // Removing these edges preserves acyclicity, so Calls.Valid alone
        // cannot detect this change.
        assert!(!program.edges.is_empty());
        program.edges.clear();
        let err = proof::prove(&work, &program, source)
            .err()
            .expect("the lexical call sites are still present")
            .to_string();
        assert!(
            err.contains("decide") && err.contains("callsMatch"),
            "{err}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn calls_reject_cycles_and_unknown_bindings_in_certificates() -> Result<()> {
    let source = "
        const f = (x: bigint): bigint => g(x);
        const f_ensures = (x: bigint, result: bigint): boolean => result === x;
        const g = (x: bigint): bigint => x;
        const g_ensures = (x: bigint, result: bigint): boolean => result === x;
    ";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for bad in [(2, 0), (0, 10), (0, 1)] {
        let mut program = program::translate(source)?;
        assert_eq!(program.edges, vec![(0, 2)]);
        program.edges.push(bad);
        let err = proof::prove(&work, &program, source)
            .err()
            .expect("call graph should fail")
            .to_string();
        assert!(
            err.contains("decide") && err.contains("Calls.Valid"),
            "{err}"
        );
    }
    Ok(())
}

#[test]
fn dependency_audit_rejects_untrusted_axioms() {
    assert_eq!(
        proof::audited_theorem("'a' does not depend on any axioms"),
        Some("a")
    );
    assert_eq!(
        proof::audited_theorem("'b' depends on axioms: [propext, Classical.choice, Quot.sound]"),
        Some("b")
    );
    for invalid in ["sorryAx", "Lean.ofReduceBool", "fake", "propext, fake", ""] {
        assert_eq!(
            proof::audited_theorem(&format!("'a' depends on axioms: [{invalid}]")),
            None
        );
    }
    assert!(proof::audited_theorem("'a' depends on axioms: [propext]\nextra").is_none());
}

#[test]
#[ignore = "requires Lean"]
fn lowering_cannot_change_the_proved_function() -> Result<()> {
    let source = "function identity(x: bigint): bigint { return x; }
        function identity_ensures(x: bigint, r: bigint): boolean { return true; }";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let program = program::translate(source)?;
    let original = proof::prove(&work, &program, source)?.certificate;
    assert!(original.contains("Term.Satisfies (src0 x0) (src1 x0)"));
    assert!(original.contains("bridge0.mp checked0"));
    // Even this deliberately weak contract cannot authorize a mismatching
    // lowering. The equation between the two evaluations must still hold.
    let tampered = original.replacen(":= (src0 v0).out", ":= Outcome.ret 0", 1);
    assert_ne!(tampered, original);
    let file = work.join("Changed.lean");
    fs::write(&file, tampered)?;
    let error = lean(&work, &file, &[]).unwrap_err().to_string();
    assert!(
        error.contains("rfl") || error.contains("type mismatch"),
        "{error}"
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn rounding_witnesses_and_literals_are_kernel_checked() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = include_str!("../../../proofs/rounding.ts");
    let program = program::translate(source)?;
    let input = work.join("input.ts");
    fs::write(&input, source)?;
    typecheck(&compiler(), &input)?;
    let report = proof::prove(&work, &program, source)?;
    assert_eq!(report.failures, 4);
    assert!(report.messages[0].contains("9007199254740992.0"));
    assert!(report.messages[1].contains("5e-324"));
    assert!(report.messages[2].contains("isNonzeroSquare: counterexample (5e-324)"));
    assert!(report.messages[3].contains("plusZero: counterexample (-0)"));
    let good = report.certificate;
    assert!(good.contains("by decide +kernel"));
    let bad = good.replacen(
        "Source.numberLiteral source_numbers 0 [49] 4607182418800017408",
        "Source.numberLiteral source_numbers 0 [49] 0",
        1,
    );
    assert_ne!(bad, good);
    let file = work.join("WrongLiteral.lean");
    fs::write(&file, bad)?;
    let error = lean(&work, &file, &[]).unwrap_err().to_string();
    assert!(error.contains("decide"), "{error}");
    Ok(())
}

#[test]
fn quoted_occurrences_include_type_annotations_and_duplicate_values() -> Result<()> {
    let source = r#"
        type Key = "a" | "\x62";
        // "ignored"
        function f(x: Key): string { return x === '\u0061' ? "\u{1f600}" : "\ud800"; }
        function f_ensures(x: Key, r: string): boolean { return true; }
    "#;
    let program = program::translate(source)?;
    assert_eq!(
        program.quoted,
        vec![
            vec![97],
            vec![98],
            vec![97],
            vec![55357, 56832],
            vec![55296]
        ]
    );
    assert!(program
        .definitions
        .contains("Source.literal source_strings 2 [97]"));
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn changing_string_decoding_cannot_create_a_proof() -> Result<()> {
    let source = r#"function mark(): string { return "\u{1f600}"; }
        function mark_ensures(r: string): boolean { return true; }"#;
    let mut program = program::translate(source)?;
    // Replace the decoded value consistently in both the occurrence table
    // and implementation, leaving the literal in the source untouched.
    program.quoted[0] = vec![65];
    assert!(program.definitions.contains("[55357, 56832]"));
    program.definitions = program.definitions.replace("[55357, 56832]", "[65]");
    let temp = tempfile::tempdir()?;
    let error = proof::prove(&temp.path().canonicalize()?, &program, source)
        .err()
        .expect("literal must match the original spelling")
        .to_string();
    assert!(
        error.contains("decide") && error.contains("Source.strings"),
        "{error}"
    );
    Ok(())
}

#[test]
fn numeric_proofs_use_source_digits_including_indices() -> Result<()> {
    for raw in [
        "9007199254740993",
        "0b101_101",
        "1e-9999999",
        "1.00000000000000001",
    ] {
        let source = format!(
            "function f(xs: readonly bigint[]): bigint {{ return xs[ /* 検査 */ {raw}]; }}
             function f_ensures(xs: readonly bigint[], r: bigint): boolean {{ return true; }}"
        );
        let program = program::translate(&source)?;
        let call = format!(
            "Source.numberLiteral source_numbers 0 {:?} ",
            raw.as_bytes()
        );
        assert!(program.definitions.contains(&call), "{raw}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn decimal_rounding_is_checked_independently_of_the_contract() -> Result<()> {
    let source = "
        function sum(): number { return .1 + 2e-1; }
        function sum_ensures(r: number): boolean { return r === 0.3; }
        function tiny(): number { return 5e-324; }
        function tiny_ensures(r: number): boolean { return true; }";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let input = work.join("input.ts");
    fs::write(&input, source)?;
    typecheck(&compiler(), &input)?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 1);
    assert!(report.messages[0].contains("sum: counterexample (), postcondition false"));
    let bad = report.certificate.replacen(
        "Source.numberLiteral source_numbers 3 [53, 101, 45, 51, 50, 52] 1 ",
        "Source.numberLiteral source_numbers 3 [53, 101, 45, 51, 50, 52] 0 ",
        1,
    );
    assert_ne!(bad, report.certificate);
    let file = work.join("WrongDecimal.lean");
    fs::write(&file, bad)?;
    let error = lean(&work, &file, &[]).unwrap_err().to_string();
    assert!(error.contains("decide"), "{error}");
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn nested_counterexamples_require_representable_numbers() -> Result<()> {
    let source = "
        type Reading = { readonly x: number };
        function good(sample: Reading, items: readonly Reading[]): boolean { return true; }
        function good_ensures(sample: Reading, items: readonly Reading[], r: boolean): boolean {
            return r && items.every(item => Number.isFinite(item.x));
        }
    ";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 1);
    assert!(report.messages[0].contains("[{ x: NaN }]"));
    // The contract is still false for this fake rank. Only the input
    // premise for the array element prevents this bogus counterexample.
    let changed = report.certificate.replace(
        "[(Record0.variant0 JSNumber.nan)]",
        "[(Record0.variant0 (JSNumber.ord 9223372036854775807))]",
    );
    assert_ne!(changed, report.certificate);
    let file = work.join("Impossible.lean");
    fs::write(&file, changed)?;
    let error = lean(&work, &file, &[]).unwrap_err().to_string();
    assert!(error.contains("decide"), "{error}");
    Ok(())
}

#[test]
fn compiler_directives_cannot_disable_type_checking() {
    let file = r#"function f(): string { return "/// @ts-nocheck @ts-ignore"; }
        function f_ensures(r: string): boolean { return r === "/// @ts-nocheck @ts-ignore"; }"#;
    for leading in ["", "// @ts-check", "/// regular documentation"] {
        assert!(program::translate(&format!("{leading}\n{file}")).is_ok());
    }
    for leading in [
        "// @TS-NOCHECK",
        "\u{feff}// @ts-nocheck: disabled",
        "#!/usr/bin/env node\n// @ts-NoCheck",
        "// @ts-ignore",
        "/* @ts-expect-error */",
        r#"/// <reference path="other.ts" />"#,
        r#"/// <reference types="node" />"#,
        r#"/// <reference lib="es2024" />"#,
        r#"/// <amd-dependency path="other" />"#,
        r#"/// <amd-module name="other" />"#,
    ] {
        assert!(
            program::translate(&format!("{leading}\n{file}")).is_err(),
            "{leading}"
        );
    }
}

#[test]
fn projection_requires_a_compatible_target_for_every_variant() {
    let source = "
        type Receipt = {paid: true; amount: bigint; id: string} | {paid: false; amount: bigint};
        type Summary = {amount: bigint};
        function summarize(x: Receipt): Summary { return x; }
        function summarize_ensures(x: Receipt, r: Summary): boolean { return true; }";
    assert!(program::translate(source).is_ok());
    for after in ["{paid: true}", "{id: string}", "{amount: number}"] {
        let changed = source.replace("{amount: bigint}", after);
        assert!(
            matches!(program::translate(&changed),
            Err(e) if e.contains("cannot be projected")),
            "{after}"
        );
    }
}

#[test]
fn boolean_projection_requires_both_discriminant_values() -> Result<()> {
    let source = include_str!("../../../proofs/booleanProjection.ts");
    let p = program::translate(source)?;
    assert!(p.definitions.contains("by cases a2 <;> rfl"));
    for name in [
        "exclusive1",
        "project_self1",
        "projection0_1",
        "project_path0_1_2",
    ] {
        assert!(p.record_proofs.iter().any(|x| x == name));
        assert!(p.definitions.contains(&format!("theorem {name} ")));
    }
    for changed in [
        source.replace("paid: boolean", "paid: string"),
        source.replace(
            "paid: false; readonly amount",
            "paid: false; readonly extra: bigint; readonly amount",
        ),
        source.replace("note: string };", "note: number };"),
    ] {
        assert!(program::translate(&changed).is_err(), "{changed}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn projection_preserves_field_identity_even_under_a_trivial_contract() -> Result<()> {
    let source = "
        type A = { w: string; x: bigint; y: bigint };
        type B = { y: bigint; x: bigint };
        function f(a: A): B { return a; }
        function f_ensures(a: A, result: B): boolean { return true; }
    ";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 0);
    let changed = report.certificate.replacen(
        "cast0_1 (.variant0 a0 a1 a2) = .variant0 a1 a2",
        "cast0_1 (.variant0 a0 a1 a2) = .variant0 a2 a1",
        1,
    );
    assert_ne!(changed, report.certificate);
    let file = work.join("Swapped.lean");
    fs::write(&file, changed)?;
    let error = lean(&work, &file, &[]).unwrap_err().to_string();
    assert!(
        error.contains("mismatch") || error.contains("rfl"),
        "{error}"
    );
    Ok(())
}

#[test]
fn checked_views_need_the_correct_combination_of_tags() -> Result<()> {
    let source = include_str!("../../../proofs/variants.ts");
    let p = program::translate(source)?;
    assert!(p.definitions.contains("layout0.checked layout1"));
    assert!(p.definitions.contains("layout0.checked layout2"));
    for changed in [
        source.replacen(" && x.absolute", "", 1),
        source.replacen(" && x.absolute", " && !x.absolute", 1),
        source.replacen("if (x.absolute) return BigInt(x.value.length);", "", 1),
        source.replacen("absolute: false", "absolute: true", 1),
    ] {
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err());
    }
    Ok(())
}

#[test]
fn two_boolean_properties_include_all_four_inputs() -> Result<()> {
    let source = include_str!("../../../proofs/flags.ts");
    let p = program::translate(source)?;
    assert!(p.definitions.contains("by cases a0 <;> cases a2 <;> rfl"));
    for row in source
        .lines()
        .filter(|l| l.contains("| { readonly enabled:"))
    {
        let changed = source.replace(row, "");
        assert!(program::translate(&changed).is_err(), "{row}");
    }
    Ok(())
}

#[test]
fn unknown_payload_tests_cannot_hide_other_variants() -> Result<()> {
    let source = include_str!("../../../proofs/fieldFlow.ts");
    let p = program::translate(source)?;
    assert!(p.definitions.contains("Term.asBig"));
    assert!(p.definitions.contains("Term.asText"));
    for changed in [
        source.replacen(
            "if (t.kind === \"count\" && t.value > 0n)",
            "if (t.kind === \"count\" || true)",
            1,
        ),
        source.replacen("if (\"boolean\" !== typeof t.value)", "if (true)", 1),
        source.replacen(" || y.kind !== \"title\"", "", 1),
        source.replacen("x.kind !== \"title\"", "y.kind !== \"title\"", 1),
    ] {
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err());
    }
    Ok(())
}

#[test]
fn record_intersection_is_inhabited_and_unambiguous() -> Result<()> {
    let source = include_str!("../../../proofs/intersections.ts");
    let p = program::translate(source)?;
    assert_eq!(p.records.len(), 6);
    let mixed = "type C = { a: string } | { a: bigint };
        function f(x: string | bigint): C { return { a: x }; }
        function f_ensures(x: string | bigint, r: C): boolean { return true; }";
    assert!(matches!(program::translate(mixed), Err(e) if e.contains("unique variant")));
    for changed in [
        source.replace("Stamp & (Charge | Memo)", "Charge & Memo"),
        source.replace("Stamp & (Charge | Memo)", "Stamp | Charge"),
        source.replace(
            "type Content = { readonly value: bigint }",
            "type Content = { readonly value: \"tag\" }",
        ),
        source.replace("readonly kind: string", "readonly kind: boolean"),
    ] {
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err());
    }
    Ok(())
}

#[test]
fn property_sorts_follow_the_binding_and_the_branch() -> Result<()> {
    let source = include_str!("../../../proofs/discriminated.ts");
    let program = program::translate(source)?;
    assert!(program
        .record_proofs
        .contains(&"property_tags0_1".to_string()));
    for tag in ["big", "str", "bool"] {
        assert!(program.definitions.contains(&format!(
            "Term.restrictValue [Atom.{tag}] (Term.bind (Term.ret v0) read0_1)"
        )));
    }
    for changed in [
        source.replacen("2n * r.value", "2n * r.kind", 1),
        source.replacen("if (!x.ok)", "if (x.ok)", 1),
        source.replacen("x.ok ? x.value", "true ? x.value", 1),
        source.replacen("case \"count\"", "case \"flag\"", 1),
    ] {
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err());
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn record_narrowing_is_bound_to_the_observed_branch() -> Result<()> {
    let source = "
        type Input = { ok: true; value: bigint } | { ok: false; value: string };
        function next(x: Input): bigint { return x.ok ? x.value + 1n : 0n; }
        function next_ensures(x: Input, r: bigint): boolean { return true; }";
    let mut program = program::translate(source)?;
    let before = "Term.restrictValue [Atom.big] (Term.bind (Term.ret v0) read0_1)";
    // Even a wider mask that preserves all answers on this branch has
    // to agree with the read of the original source.
    let after = "Term.restrictValue [Atom.str, Atom.big] (Term.bind (Term.ret v0) read0_1)";
    assert!(program.definitions.contains(before));
    program.definitions = program.definitions.replacen(before, after, 1);
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let error = proof::prove(&work, &program, source)
        .err()
        .expect("changed field domain");
    let message = error.to_string();
    assert!(
        message.contains("rfl") || message.contains("mismatch"),
        "{message}"
    );
    Ok(())
}

#[test]
fn object_construction_rejects_unmodeled_behavior() {
    let valid = include_str!("../../../proofs/results.ts");
    for after in [
        "{ ok: false, extra: 1n / b }",
        "{ ...other, ok: false }",
        "{ get ok() { return false; } }",
        "{ ok: true }",
        "{ ok: false, ok: false }",
        "{ [\"ok\"]: false }",
        "{ __proto__: other, ok: false }",
    ] {
        let changed = valid.replacen("{ ok: false }", after, 1);
        assert_ne!(changed, valid);
        assert!(program::translate(&changed).is_err(), "accepted {after}");
    }
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn property_initializers_run_in_source_order() -> Result<()> {
    let source = "
        type Pair = {readonly a: bigint; readonly z: bigint};
        function first(xs: readonly bigint[], y: bigint): Pair { return { z: 1n / y, a: xs[0] }; }
        function first_ensures(xs: readonly bigint[], y: bigint, result: Pair): boolean { return true; }
        function second(xs: readonly bigint[], y: bigint): Pair { return { a: xs[0], z: 1n / y }; }
        function second_ensures(xs: readonly bigint[], y: bigint, result: Pair): boolean { return true; }
    ";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let src = work.join("objects.ts");
    fs::write(&src, source)?;
    typecheck(&compiler(), &src)?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 2);
    assert!(report.messages[0].contains("([], 0n), division"));
    assert!(report.messages[1].contains("([], 0n), index out of bounds in implementation"));
    assert_eq!(report.certificate.matches("theorem readable").count(), 2);
    Ok(())
}

#[test]
fn invalid_iteration_and_missing_contracts_are_rejected() {
    let source = include_str!("../../../proofs/records.ts");
    for (before, after) in [
        ("balance = apply(balance, event);", "initial = balance;"),
        (
            "for (const event of changes)",
            "for (const event of external)",
        ),
        (
            "return result === expected;",
            "return event.kind === \"reset\";",
        ),
        ("applyPair_ensures", "different_ensures"),
        ("readonly amount: bigint", "readonly amount?: bigint"),
        ("readonly kind: \"debit\"", "readonly kind: \"credit\""),
        ("initial: bigint", "initial: number"),
        ("case \"reset\": return 0n;", "case \"reset\": break;"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(source, changed);
        assert!(program::translate(&changed).is_err(), "accepted {after}");
    }
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn failures_propagate_to_callers_and_folds() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for (source, from, to, count, expected) in [
        (
            include_str!("../../../proofs/results.ts"),
            "{ high: x, low: y }",
            "{ high: y, low: x }",
            2,
            "gap: counterexample",
        ),
        (
            include_str!("../../../proofs/records.ts"),
            "balance - event.amount",
            "balance + event.amount",
            3,
            "applyAll: counterexample",
        ),
        (
            include_str!("../../../proofs/switch.ts"),
            "case \"running\": return \"done\"",
            "case \"running\": return \"idle\"",
            2,
            "finished: counterexample (\"running\")",
        ),
    ] {
        let changed = source.replacen(from, to, 1);
        let program = program::translate(&changed)?;
        let src = work.join("input.ts");
        fs::write(&src, &changed)?;
        typecheck(&compiler(), &src)?;
        let report = proof::prove(&work, &program, &changed)?;
        assert_eq!(report.failures, count);
        assert!(report.messages.iter().any(|s| s.contains(expected)));
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn replay_binds_the_source_and_the_certificate() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let cert = temp.path().join("proof.lean");
    let src = temp.path().join("program.ts");
    let original = include_str!("../../../proofs/program.ts");
    fs::write(&src, original)?;
    assert_eq!(verify(&src, Some(&cert), None)?, ExitCode::SUCCESS);
    let body = fs::read_to_string(&cert)?;
    assert!(body.contains("theorem file_correct : FileCorrect"));
    assert_eq!(verify(&src, None, Some(&cert))?, ExitCode::SUCCESS);
    fs::write(&src, format!("{original}\n// changed snapshot\n"))?;
    assert!(verify(&src, None, Some(&cert))
        .unwrap_err()
        .to_string()
        .contains("certificate differs"));
    fs::write(&src, original)?;
    fs::write(&cert, format!("{body}\n-- changed certificate\n"))?;
    assert!(verify(&src, None, Some(&cert))
        .unwrap_err()
        .to_string()
        .contains("certificate differs"));
    assert!(verify(&src, Some(&cert), None).is_err());
    assert!(fs::read_to_string(&cert)?.ends_with("-- changed certificate\n"));
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn uniqueness_is_a_separate_source_goal() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let cert = work.join("UniqueCertificate.lean");
    let src = work.join("example.ts");
    fs::write(&src, include_str!("../../../proofs/unique.ts"))?;
    assert_eq!(
        verify_file(&src, Some(&cert), None, Mode::Unique)?,
        ExitCode::SUCCESS
    );
    assert_eq!(
        verify_file(&src, None, Some(&cert), Mode::Unique)?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    assert!(text.contains("theorem source_unique : Source.UniquelySpecified sourceText"));
    assert!(text.contains("#print axioms source_exact"));
    for i in 0..5 {
        assert!(text.contains(&format!("#print axioms unique{i}\n")));
    }
    assert!(text.contains("#print axioms unique_decided"));
    assert!(text.contains("#print axioms source_post_iff"));
    assert!(text.contains("#print axioms source_trace"));
    // Prove unbounded client code in a separate module using this
    // certificate. The example cannot rely on local simp attributes.
    let module = work.join("UniqueCertificate.olean");
    lean(
        &work,
        &cert,
        &[
            &format!("--root={}", work.display()),
            "-o",
            module.to_str().unwrap(),
        ],
    )?;
    let output = lean(&work, &ROOT.join("proofs/examples/Iterations.lean"), &[])?;
    assert!(output
        .lines()
        .map(proof::audited_theorem)
        .eq([Some("Example.next_trace"), Some("Example.next_spec")]));

    let error = verify(&src, None, Some(&cert)).unwrap_err().to_string();
    assert!(error.contains("certificate differs"), "{error}");

    let source = include_str!("../../../proofs/ambiguous.ts");
    let report = proof::verify(&work, &program::translate(source)?, source, Mode::Unique)?;
    assert_eq!(report.failures, 0);
    assert_eq!(
        report.uniqueness,
        Some(proof::Summary {
            refuted: 3,
            unknown: 0
        })
    );
    assert!(report
        .messages
        .iter()
        .any(|s| s.contains("accepts both -0 and 0.0")));
    assert!(report
        .messages
        .iter()
        .any(|s| s == "invert: unique result proved"));
    let text = &report.certificate;
    assert!(text.contains("#print axioms source_typed"));
    assert!(text.contains("#print axioms source_not_unique"));
    assert_eq!(text.matches("#print axioms ambiguous").count(), 3);
    assert!(!text.contains("theorem source_exact "));
    let weak = work.join("WeakCertificate.lean");
    fs::write(&weak, text)?;
    let weak_module = work.join("WeakCertificate.olean");
    lean(
        &work,
        &weak,
        &[
            &format!("--root={}", work.display()),
            "-o",
            weak_module.to_str().unwrap(),
        ],
    )?;
    let output = lean(&work, &ROOT.join("proofs/examples/WeakContract.lean"), &[])?;
    assert!(output
        .lines()
        .map(proof::audited_theorem)
        .eq([Some("Example.positive"), Some("Example.not_fixed")]));
    // An earlier witness already refutes the file. Changing a later
    // witness to use the same value twice must still invalidate the proof.
    let start = text.find("theorem ambiguous1 :").unwrap();
    let end = start + text[start..].find("-- end obligation").unwrap();
    let changed = text[start..end].replace("JSNumber.negZero", "(JSNumber.ord (0))");
    assert_ne!(text[start..end], changed);
    let forged = work.join("Forged.lean");
    fs::write(
        &forged,
        format!("{}{}{}", &text[..start], changed, &text[end..]),
    )?;
    let error = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(error.contains("unsolved goals"), "{error}");
    assert_eq!(
        verdict(&program::translate(source)?, report),
        ExitCode::FAILURE
    );

    // If a function violates the contract itself the stronger goal also
    // fails. There is no inference that the postcondition is ambiguous.
    let source = include_str!("../../../proofs/broken.ts");
    let report = proof::verify(&work, &program::translate(source)?, source, Mode::Unique)?;
    assert_eq!(report.failures, 3);
    assert_eq!(report.uniqueness, None);
    assert!(report
        .certificate
        .contains("#print axioms source_not_unique"));
    assert!(!report.certificate.contains("theorem ambiguous0 :"));
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn postconditions_are_checked_on_unreturned_candidates() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = include_str!("../../../proofs/partialSpec.ts");
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert_eq!(report.failures, 0);
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    assert_eq!(
        report.totality,
        Some(proof::Summary {
            refuted: 3,
            unknown: 0
        })
    );
    assert!(report.messages.starts_with(&[
        "unit: partial specification (false, 0n), division or remainder by zero".to_owned(),
        "fixed: partial specification (NaN), BigInt requires a finite integer".to_owned(),
        "letter: partial specification (\"\"), index out of bounds".to_owned(),
    ]));
    let text = &report.certificate;
    assert_eq!(text.matches("#print axioms partialPost").count(), 3);
    assert!(text.contains("#print axioms source_unique"));
    assert!(text.contains("#print axioms source_not_total"));
    assert!(text.contains("#print axioms source_pair_decision"));
    assert!(text.contains("#print axioms unique_entry"));
    assert!(text.contains("#print axioms total_decided"));
    assert!(!text.contains("#print axioms source_callable"));
    assert!(!text.contains("#print axioms source_decision"));
    // The fourth specification still determines a Boolean on every
    // candidate. Prove a concrete client theorem using both reports.
    let safe = work.join("SafePost.lean");
    fs::write(
        &safe,
        format!(
            "{text}\n{}",
            r#"
open Source.Scalar
theorem safe_spec (z : Int) (b : Bool) :
    invoke sourceText declarations 7 [.big z] = some (.ok (.bool b)) ↔ (b = true ↔ z = 1) := by
  obtain ⟨v, _, returned, decides⟩ := source_pair_decision (i := 6) (j := 7)
    (by decide +kernel) (by decide +kernel) signature3.1 .nil
  have actual := returned.1
  rw [interpret6] at actual
  change (some (.ok (.big 1)) : Option (Except Fault Datum)) = some (.ok v) at actual
  cases actual
  simpa only [List.nil_append, Datum.big.injEq, eq_comm] using decides _ (.big z .nil) b
#print axioms safe_spec
"#
        ),
    )?;
    let output = lean(&work, &safe, &[])?;
    assert_eq!(
        output.lines().last().and_then(proof::audited_theorem),
        Some("safe_spec")
    );
    let forged = work.join("WrongPost.lean");
    let changed = text.replace(
        "[Source.Scalar.Datum.num JSNumber.nan] .conversion := by",
        "[Source.Scalar.Datum.num JSNumber.nan] .bounds := by",
    );
    assert_ne!(text, &changed);
    fs::write(&forged, changed)?;
    let error = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(
        error.contains("decide") && error.contains("failure"),
        "{error}"
    );
    assert_eq!(verdict(&program, report), ExitCode::FAILURE);

    let path = work.join("example.ts");
    let cert = work.join("both.lean");
    fs::write(&path, include_str!("../../../proofs/uniqueData.ts"))?;
    assert_eq!(
        verify_file(&path, Some(&cert), None, Mode::Exact)?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    assert!(text.contains("#print axioms source_callable"));
    assert!(text.contains("#print axioms source_decision"));
    assert!(text.contains("#print axioms source_trace"));
    // Totality alone does not require the postcondition to determine a value.
    fs::write(&path, include_str!("../../../proofs/ambiguous.ts"))?;
    let cert = work.join("total.lean");
    assert_eq!(
        verify_file(&path, Some(&cert), None, Mode::Total)?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    assert!(text.contains("#print axioms source_total"));
    assert!(text.contains("#print axioms source_callable"));
    assert!(!text.contains("#print axioms source_unique"));
    assert!(!text.contains("#print axioms source_decision"));
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn counterexamples_and_unknown_are_distinct() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let cert = temp.path().join("proof.lean");
    let src = temp.path().join("broken.ts");
    fs::write(&src, include_str!("../../../proofs/broken.ts"))?;
    assert_eq!(verify(&src, Some(&cert), None)?, ExitCode::FAILURE);
    assert_eq!(verify(&src, None, Some(&cert))?, ExitCode::FAILURE);
    let body = fs::read_to_string(&cert)?;
    assert!(body.contains("theorem file_refuted : ¬ FileCorrect"));
    assert_eq!(body.matches("theorem cause").count(), 3);
    assert!(!body.contains("theorem file_correct"));
    assert_eq!(body.matches("#print axioms failed").count(), 3);
    assert!(body.contains("⟨.pair 0 1, .proved⟩"));
    assert!(body.contains("⟨.pair 2 3, .refuted⟩"));
    assert!(body.contains("#print axioms source_assessed"));
    assert!(body.contains("#print axioms source_decided"));
    let wrong = body.replacen(
        "= .implementation .divisor := by decide +kernel",
        "= .contract .divisor := by decide +kernel",
        1,
    );
    assert_ne!(body, wrong);
    let work = temp.path().canonicalize()?;
    let changed = work.join("WrongCause.lean");
    fs::write(&changed, wrong)?;
    let error = lean(&work, &changed, &[]).unwrap_err().to_string();
    assert!(
        error.contains("decide") && error.contains("judge"),
        "{error}"
    );
    let unproved = temp.path().join("unproved.lean");
    // No sample in this fixture is ±7. Universal proof must still fail.
    fs::write(
        &src,
        "type A = bigint;\r\n// first\r\n/* 😀 */ const f = (x: A): bigint => x;\r\nfunction f_ensures(x: A,r: bigint): boolean { return r*r !== 49n; }",
    )?;
    let error = verify(&src, Some(&unproved), None).unwrap_err();
    assert!(error.to_string().contains("Certificate.lean"), "{error}");
    assert!(
        error
            .to_string()
            .contains("f at 3:16 with f_ensures at 4:10"),
        "{error}"
    );
    assert!(!unproved.exists());
    // Adding a refutation should retain both the open task and the
    // verified helper. The successful helper cannot justify the open law.
    let mixed = format!(
        "{}
        function good(x: bigint): bigint {{ return x; }}
        function good_ensures(x: bigint, r: bigint): boolean {{ return r === x; }}
        function bad(x: bigint): bigint {{ return x; }}
        function bad_ensures(x: bigint, r: bigint): boolean {{ return false; }}",
        fs::read_to_string(&src)?
    );
    let program = program::translate(&mixed)?;
    let report = proof::prove(&work, &program, &mixed)?;
    assert_eq!(report.failures, 1);
    assert_eq!(report.unknown, 1);
    assert_eq!(
        report.messages,
        [
            "bad: counterexample (0n), postcondition false",
            "f: unknown",
            "good: proved"
        ]
    );
    assert!(report.certificate.contains("⟨.pair 0 1, .unknown⟩"));
    assert!(report.certificate.contains("⟨.pair 2 3, .proved⟩"));
    assert!(report.certificate.contains("⟨.pair 4 5, .refuted⟩"));
    assert!(report.certificate.contains("#print axioms source_assessed"));
    assert!(!report.certificate.contains("theorem source_decided"));
    let forged = report
        .certificate
        .replace("⟨.pair 0 1, .unknown⟩", "⟨.pair 0 1, .proved⟩");
    fs::write(&changed, forged)?;
    let error = lean(&work, &changed, &[]).unwrap_err().to_string();
    assert!(
        error.contains("trivial") || error.contains("type mismatch"),
        "{error}"
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn short_circuit_and_eager_evaluation() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input.ts");
    fs::write(
        &src,
        r#"
        function f(x:bigint):boolean {return x === 0n || (x !== 0n && 5n % x === 0n);}
        function f_ensures(x:bigint,r:boolean):boolean {return x === 0n ? r : r === (5n % x === 0n);}
        function g(x:bigint):bigint {const k=x+1n; return k===0n?0n:1n/k;}
        function g_ensures(x:bigint,r:bigint):boolean {return x===-1n || r===1n/(x+1n);}
    "#,
    )?;
    assert_eq!(verify(&src, None, None)?, ExitCode::SUCCESS);
    for (source, expected) in [
        (
            r#"function liar(x: string | number): x is string { return true; }
            function bad(x: string | number): string | undefined {
                if (liar(x)) return x;
                return undefined;
            }
            function bad_ensures(x: string | number, result: string | undefined): boolean {
                return true;
            }"#,
            "bad: counterexample (0), narrowed value has the wrong type",
        ),
        (
            r#"function text(x: string | number): x is string {return true;}
            function f(x: string | number): string {if (text(x)) return x; return "";}
            function f_ensures(x: string | number, r: string): boolean {return true;}"#,
            "wrong type in implementation",
        ),
        (
            "function f(x:bigint):bigint {const ignored=1n/x; return 0n;}
          function f_ensures(x:bigint,r:bigint):boolean{return r===0n;}",
            "in implementation",
        ),
        (
            "function f(x:bigint):bigint {return 0n;}
          function f_ensures(x:bigint,r:bigint):boolean{return 0n/x===r;}",
            "in contract",
        ),
        (
            "function f(x:bigint):bigint {return 1n/x;}
          function f_ensures(x:bigint,r:bigint):boolean{return true;}
          function g():bigint {return f(0n);}
          function g_ensures(r:bigint):boolean{return true;}",
            "g: counterexample (), division",
        ),
        (
            r#"function f(s:string):string {return s==="\ud800"?"":s;}
           function f_ensures(s:string,r:string):boolean{return s===r;}"#,
            r#""\ud800""#,
        ),
    ] {
        let program = program::translate(source)?;
        let report = proof::prove(temp.path(), &program, source)?;
        assert!(
            report.messages.iter().any(|m| m.contains(expected)),
            "{:?}",
            report.messages
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_checks_the_guard_and_each_self_call() -> Result<()> {
    let source = include_str!("../../../proofs/recursion.ts");
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for (from, to) in [
        ("n <= 0n", "n < 0n"),
        (
            "1n + magnitudeOfCount(n - 1n)",
            "1n + magnitudeOfCount(n + 1n)",
        ),
    ] {
        let changed = source.replacen(from, to, 1);
        assert_ne!(changed, source);
        // These edits preserve the binding list, literal tables, and edges.
        let err = proof::prove(&work, &program, &changed)
            .err()
            .expect("invalid source recursion")
            .to_string();
        assert!(
            err.contains("decide") && err.contains("callsMatch"),
            "{err}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn integer_tokens_are_checked_even_under_a_weak_contract() -> Result<()> {
    let source = "const k = (): bigint => 0Xffff_ffff_ffff_ffffn;
        const k_ensures = (x: bigint): boolean => true;";
    let mut program = program::translate(source)?;
    assert_eq!(program.integers, ["0xffffffffffffffff"]);
    program.integers[0] = "1".into();
    program.definitions = program.definitions.replace("0xffffffffffffffff", "1");
    let temp = tempfile::tempdir()?;
    let error = proof::prove(&temp.path().canonicalize()?, &program, source)
        .err()
        .expect("modified integer should fail")
        .to_string();
    assert!(
        error.contains("decide") && error.contains("Source.integers"),
        "{error}"
    );
    Ok(())
}

#[test]
fn unfounded_recursion_is_rejected() {
    let valid = include_str!("../../../proofs/recursion.ts");
    for (from, to) in [
        ("n <= 0n", "n <= -1n"),
        ("n - 1n", "n + 1n"),
        ("n - 1n", "n - 0n"),
        ("return 0n", "return triangular(n - 1n)"),
        (
            "triangular(n - 1n)",
            "sumOfOdds(n - 1n) + triangular(n - 1n)",
        ),
    ] {
        let changed = valid.replacen(from, to, 1);
        assert_ne!(changed, valid);
        assert!(program::translate(&changed).is_err(), "accepted {to}");
    }
}

#[test]
fn length_conversions_require_the_builtin() {
    for source in [
        "function f(x:string):bigint{return BigInt(x);}",
        "function f(x:string):bigint{return BigInt(x.length, 0);}",
        "function f(x:string):bigint{return BigInt?.(x.length);}",
        "function f(x:string, BigInt:bigint):bigint{return BigInt(x.length);}",
        "function f(x:{length: string}):bigint{return BigInt(x.length);}",
    ] {
        let ty = source
            .split("):bigint")
            .next()
            .unwrap()
            .strip_prefix("function f(")
            .unwrap();
        let file =
            format!("{source} function f_ensures({ty}, r:bigint):boolean {{ return true; }}");
        assert!(program::translate(&file).is_err(), "accepted {file}");
    }
}

#[test]
fn callbacks_must_be_declared_and_precisely_typed() {
    let source = include_str!("../../../proofs/transform.ts");
    for after in [
        "xs.map(x => [x])",
        "xs.map(async x => x)",
        "xs.map(x => {return x;})",
        "xs.map((x, i, array) => x)",
        "xs.map(magnitude_ensures)",
        "xs.map(positive, xs)",
        "xs.filter(magnitude_ensures)",
        "xs.map?.(magnitude)",
        "xs.map(absent)",
    ] {
        let changed = source.replace("xs.map(magnitude)", after);
        assert!(program::translate(&changed).is_err(), "{after}");
    }
    let source = include_str!("../../../proofs/initial.ts");
    for after in [
        "xs.reduce(add)",
        "xs.reduce(add, 0n, 1n)",
        "xs.reduce(both, 0n)",
        "xs.reduce(add_ensures, 0n)",
        "xs.reduce((a, b, i, array) => a + b, 0n)",
        "xs.reduce(add, [xs])",
    ] {
        let changed = source.replace("xs.reduce(add, 0n)", after);
        assert!(program::translate(&changed).is_err(), "{after}");
    }
}

#[test]
fn quantifiers_are_closed_specification_expressions() {
    let source = include_str!("../../../proofs/extrema.ts");
    let quantifier = |expression: &str| {
        program::translate(&source.replacen("xs.every(x => result >= x)", expression, 1))
    };
    assert_eq!(
        quantifier("xs.some(x => x as bigint)").unwrap().definitions,
        quantifier("xs.some(x => x)").unwrap().definitions
    );
    for predicate in [
        "xs.map(x => maximum(x, xs))",
        "xs.every(async x => true)",
        "xs.every((x, i, array) => true)",
        "xs.every((x, x) => true)",
        "xs.every((x, i) => i = 0)",
        "xs.every((x, Number) => Number.isNaN(0))",
        "xs.every(result => result > 0n)",
        "xs.every(x => maximum(x, xs) === x)",
        "xs.some(x => {return true;})",
        "xs.some(x => x as bigint | number)",
        "xs.some(x => true, false)",
        "xs.some?.(x => true)",
    ] {
        let changed = source.replacen("xs.every(x => result >= x)", predicate, 1);
        assert_ne!(source, changed);
        assert!(
            program::translate(&changed).is_err(),
            "accepted {predicate}"
        );
    }
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn quantified_bounds_membership_and_callers() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let valid = include_str!("../../../proofs/extrema.ts");
    let src = work.join("input.ts");
    fs::write(&src, valid)?;
    assert_eq!(verify(&src, None, None)?, ExitCode::SUCCESS);
    for (after, names) in [
        ("best", vec!["maximum", "width"]),
        // Increasing the upper bound preserves the two inequalities but
        // violates membership in the set of candidates.
        ("x > best ? x + 1n : best", vec!["maximum"]),
    ] {
        let changed = valid.replacen("x > best ? x : best", after, 1);
        fs::write(&src, &changed)?;
        typecheck(&compiler(), &src)?;
        let report = proof::prove(&work, &program::translate(&changed)?, &changed)?;
        assert_eq!(report.failures, names.len(), "{:?}", report.messages);
        for name in names {
            assert!(report
                .messages
                .iter()
                .any(|m| m.starts_with(&format!("{name}: counterexample"))));
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn invariants_are_checked_for_empty_and_nonempty_prefixes() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let valid = include_str!("../../../proofs/invariants.ts");
    let src = work.join("input.ts");
    let cert = work.join("proof.lean");
    fs::write(&src, valid)?;
    assert_eq!(verify(&src, Some(&cert), None)?, ExitCode::SUCCESS);
    let proof = fs::read_to_string(&cert)?;
    assert_eq!(proof.matches("theorem prefixes").count(), 3);
    for (before, after, expected) in [
        (
            "result === start",
            "result > start",
            "addDistances: counterexample (0n, [])",
        ),
        (
            "count + 1n",
            "count + 2n",
            "countFrom: counterexample (0n, [0n])",
        ),
        (
            "event.amount > highest",
            "event.amount < highest",
            "highWaterMark: counterexample",
        ),
    ] {
        let changed = valid.replacen(before, after, 1);
        assert_ne!(changed, valid);
        fs::write(&src, &changed)?;
        typecheck(&compiler(), &src)?;
        let program = program::translate(&changed)?;
        let report = proof::prove(&work, &program, &changed)?;
        assert_eq!(report.failures, 1);
        assert!(
            report.messages[0].contains(expected),
            "{:?}",
            report.messages
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn recursion_and_bounds_regressions() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for (source, from, to, expected) in [
        (
            include_str!("../../../proofs/initial.ts"),
            "xs.reduce(add, 0n)",
            "xs.reduce(add, 1n / 0n)",
            "sum: counterexample ([]), division or remainder by zero in implementation",
        ),
        (
            include_str!("../../../proofs/transform.ts"),
            "result[i] === x || result[i] === -x",
            "result[0] === x || result[0] === -x",
            "distances: counterexample ([0n, 1n])",
        ),
        (
            include_str!("../../../proofs/collections.ts"),
            "Object.is(result, expected)",
            "result === expected",
            "sum: counterexample (NaN, []), postcondition false",
        ),
        (
            include_str!("../../../proofs/text.ts"),
            r#"result === "\uD83D""#,
            r#"result === "😀""#,
            "firstUnit: counterexample (), postcondition false",
        ),
        (
            include_str!("../../../proofs/nullish.ts"),
            "b === 0n ? 0n : undefined",
            "b === 0n ? undefined : 0n",
            "safeQuotient: counterexample (0n, 0n), division",
        ),
        (
            include_str!("../../../proofs/lookup.ts"),
            "if (!Number.isInteger(i)) return fallback;",
            "",
            "counterexample ([], NaN, 0n), index out of bounds",
        ),
        (
            include_str!("../../../proofs/lookup.ts"),
            "i >= xs.length",
            "i > xs.length",
            "counterexample ([], -0, 0n), index out of bounds",
        ),
        (
            include_str!("../../../proofs/lookup.ts"),
            "Number.isInteger(i)",
            "Number.isFinite(i)",
            "counterexample ([0n], 5e-324, 0n), index out of bounds",
        ),
        (
            include_str!("../../../proofs/division.ts"),
            "r - b : r + b",
            "r + b : r + b",
            "normalize: counterexample (-1n, -2n)",
        ),
        (
            include_str!("../../../proofs/recursion.ts"),
            "n + triangular(n - 1n)",
            "n + triangular(n - 1n) + 1n",
            "triangular: counterexample (1n)",
        ),
        (
            include_str!("../../../proofs/arrays.ts"),
            "if (xs.length === 0) return fallback;",
            "",
            "index out of bounds in implementation",
        ),
        (
            include_str!("../../../proofs/arrays.ts"),
            "xs.length > 0",
            "xs.length >= 0",
            "index out of bounds in contract",
        ),
        (
            include_str!("../../../proofs/arrays.ts"),
            "xs[xs.length - 1]",
            "xs[xs.length - 0]",
            "index out of bounds in implementation",
        ),
    ] {
        let changed = source.replacen(from, to, 1);
        let program = program::translate(&changed)?;
        let src = work.join("input.ts");
        fs::write(&src, &changed)?;
        typecheck(&compiler(), &src)?;
        let report = proof::prove(&work, &program, &changed)?;
        assert!(
            report.messages.iter().any(|s| s.contains(expected)),
            "{:?}",
            report.messages
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn narrowing_cannot_drop_reachable_payloads() -> Result<()> {
    let source = include_str!("../../../proofs/flow.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let mut program = program::translate(source)?;
    let before = "[Atom.big] (.guard pred2.target) true";
    let after = "[Atom.str] (.guard pred2.target) true";
    assert!(program.definitions.contains(before));
    program.definitions = program.definitions.replacen(before, after, 1);
    let error = proof::prove(&work, &program, source)
        .err()
        .expect("the guard can return true on bigints")
        .to_string();
    assert!(
        error.contains("decide") && error.contains("covers"),
        "{error}"
    );

    let changed = source.replace("x < 0n ? -x : x", "x < 0n ? x : -x");
    let report = proof::prove(&work, &program::translate(&changed)?, &changed)?;
    assert_eq!(report.failures, 1);
    assert!(report
        .messages
        .iter()
        .any(|m| m.starts_with("score: counterexample")));
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn conversions_require_integrality_and_preserve_negative_zero_only_for_number() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = include_str!("../../../proofs/loss.ts");
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 5);
    for expected in [
        "lossy: counterexample (9007199254740993n), postcondition false",
        "unchecked: counterexample (NaN), BigInt requires a finite integer in implementation",
        "fromFinite: counterexample (5e-324), BigInt requires a finite integer in implementation",
        "losesSign: counterexample (-0), postcondition false",
        "invalidContract: counterexample (NaN), BigInt requires a finite integer in contract",
    ] {
        assert!(report.messages.iter().any(|m| m == expected), "{expected}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn numeric_builtins_preserve_eager_argument_faults() -> Result<()> {
    let source = "
        const min = (x: bigint): number => Math.min(0 / 0, Number(1n / x));
        const min_ensures = (x: bigint, result: number): boolean => true;
        const max = (xs: readonly number[]): number => Math.max(0 / 0, xs[0]);
        const max_ensures = (xs: readonly number[], result: number): boolean => true;
        const field = (x: { length: number }): bigint => BigInt(x.length);
        const field_ensures = (x: { length: number }, result: bigint): boolean => true;
    ";
    let temp = tempfile::tempdir()?;
    let report = proof::prove(
        &temp.path().canonicalize()?,
        &program::translate(source)?,
        source,
    )?;
    for detail in [
        "division or remainder by zero",
        "index out of bounds",
        "BigInt requires a finite integer",
    ] {
        assert!(
            report.messages.iter().any(|s| s.contains(detail)),
            "{detail}: {:?}",
            report.messages
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn array_limit_distinguishes_extra_properties_from_length_assignment() -> Result<()> {
    let source = include_str!("../../../proofs/overflow.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 2);
    let messages = report.messages.join("\n");
    assert!(messages
        .contains("push: counterexample (array(length 4294967295), \"\"), postcondition false"));
    assert!(messages.contains("double: counterexample (array(length 4294967295)), array exceeds"));
    assert!(report.translated.is_empty());
    for theorem in [
        "theorem source_cause0 : ∃ inputs",
        "theorem source_cause1 : ∃ inputs",
        "Term.false_post (src0",
        "Term.failed_body (src2",
        "theorem source_refuted : ¬ Source.ProgramCorrect sourceText",
    ] {
        assert!(report.certificate.contains(theorem), "{theorem}");
    }
    assert!(!report.certificate.contains("trace \"capacity"));

    let weakened = source.replace("BigInt(result.length) === BigInt(xs.length) + 1n", "true");
    let report = proof::prove(&work, &program::translate(&weakened)?, &weakened)?;
    assert_eq!(report.failures, 1);
    assert!(report.messages[0].starts_with("double:"));
    Ok(())
}

#[test]
fn array_literals_cannot_hide_holes_or_mismatched_payloads() {
    let source = include_str!("../../../proofs/concat.ts");
    for changed in [
        "[, ...xs]",
        "[name, , ...xs]",
        "[...name]",
        "[1n, ...xs]",
        "xs.concat(1n)",
        "xs.concat(...xs)",
    ] {
        let program = source.replace("[name, ...xs]", changed);
        assert_ne!(program, source);
        assert!(program::translate(&program).is_err(), "{changed}");
    }
}

#[test]
fn guards_recognize_only_nullish_loose_comparisons() -> Result<()> {
    let source = include_str!("../../../proofs/presence.ts");
    let program = program::translate(source)?;
    assert_eq!(program.claims.len(), 6);
    for part in [
        "(.neg (.missing .either))",
        "(.either (.missing .null) (.missing .undef))",
        "(.both (.test .str) (.neg (.missing .null)))",
        "(.either .null .undef)",
    ] {
        assert!(program.definitions.contains(part), "missing {part}");
    }
    for source in [
        "function f(x: string | null): x is string { return x != ''; }",
        "function f(x: number | null): x is number { return 0 != x; }",
        "function f(undefined: string | undefined): undefined is string { return undefined != undefined; }",
        "function undefined(x: string): x is string { return true; }
         function f(x: string | undefined): x is string { return x !== undefined; }",
        "function f(x: string | undefined, undefined: string): boolean { return x != undefined; }
         function f_ensures(x: string | undefined, undefined: string, r: boolean): boolean { return true; }",
    ] {
        assert!(program::translate(source).is_err(), "{source}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn strict_null_check_can_miss_undefined() -> Result<()> {
    let source = "function hasValue(x: bigint | null | undefined): x is bigint {
        return null !== x;
    }";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let input = work.join("input.ts");
    fs::write(&input, source)?;
    typecheck(&compiler(), &input)?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!(report.failures, 1);
    assert!(report.messages[0].contains("x = undefined, returns true"));
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_numeric_occurrences_keep_decimal_signs_apart_from_binary_operations() -> Result<()> {
    let source = "
      function adjust(fee: number): number { return 0xFE-1 + (fee+1) + .125E-1; }
      function adjust_ensures(fee: number, r: number): boolean {
          return Object.is(r, 253. + (fee + 1) + 12.5e-3);
      }";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let mut program = program::translate(source)?;
    let report = proof::prove(&work, &program, source)?;
    assert!(report.translated.is_empty());
    assert_eq!(report.failures, 0);
    // Simultaneous change to the code and the table must still be
    // rejected even if their spelling would give the same rounded value.
    assert_eq!(program.numerals[0].0, b"0xFE");
    program.numerals[0].0 = b"254".to_vec();
    program.definitions = program
        .definitions
        .replace("[48, 120, 70, 69]", "[50, 53, 52]");
    let error = proof::prove(&work, &program, source)
        .err()
        .expect("changed numeral")
        .to_string();
    assert!(
        error.contains("Source.numerals") && error.contains("decide"),
        "{error}"
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn mixed_file_carries_exact_source_subset_and_its_counterexamples() -> Result<()> {
    let source = "
      function id(x: bigint): bigint { return x; }
      function id_ensures(x: bigint, r: bigint): boolean { return r === x; }
      type Point = { readonly x: bigint };
      function coord(p: Point): bigint { return p.x; }
      function coord_ensures(p: Point, r: bigint): boolean { return r === p.x; }
      function second(x: bigint): bigint { return id(x); }
      function second_ensures(x: bigint, r: bigint): boolean { return r === x; }";
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    for bad in [false, true] {
        let text = if bad {
            source.replace("return id(x)", "return id(-x)")
        } else {
            source.to_string()
        };
        let program = program::translate(&text)?;
        // A primitive assertion is handled by the direct reader. Use an
        // intersection after lowering to exercise its explicit boundary
        // between type syntax and the bitwise AND operator.
        let mixed = text.replace("return p.x;", "return p.x as bigint & unknown;");
        let report = proof::prove(&work, &program, &mixed)?;
        assert_eq!(report.failures, usize::from(bad));
        assert_eq!(report.translated, ["coord"]);
        assert!(report
            .certificate
            .contains("def directTasks : List Coverage.Task := [.pair 0 1, .pair 4 5]"));
        assert!(report.certificate.contains(if bad {
            "theorem subset_refuted"
        } else {
            "theorem subset_correct"
        }));
        assert!(!report.certificate.contains("theorem source_correct :"));
        assert!(!report.certificate.contains("theorem source_typed :"));
        assert_eq!(
            report
                .certificate
                .contains("#print axioms subset_typed_results"),
            !bad
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn recursive_step_is_bound_to_the_source_even_for_a_weak_contract() -> Result<()> {
    let source = "
        function total(n: bigint): bigint {
            if (n <= 0n) return 0n;
            return n + total(n - 1n);
        }
        function total_ensures(n: bigint, result: bigint): boolean { return true; }";
    let program = program::translate(source)?;
    let changed = source.replace("n + total", "n - total");
    let temp = tempfile::tempdir()?;
    // Both definitions terminate and satisfy the contract. Neither the
    // call graph nor the literal table can distinguish the changed step.
    let error = proof::prove(&temp.path().canonicalize()?, &program, &changed)
        .err()
        .expect("changed recurrence")
        .to_string();
    assert!(error.contains("rfl") && error.contains("total"), "{error}");
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_interpreter_checks_nullish_choice_and_callback_scope() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = "
        type Maybe = bigint | null;
        function defaultThree(a: Maybe): bigint { return a ?? 3n; }
        function defaultThree_ensures(a: Maybe, result: bigint): boolean { return true; }
        function compare(xs: readonly bigint[], b: bigint): boolean {
            return xs.includes(b);
        }
        function compare_ensures(xs: readonly bigint[], b: bigint, r: boolean): boolean {
            return xs.every(x => b === b);
        }";
    let program = program::translate(source)?;
    // Both edits preserve every declaration, call site and literal. The
    // independent interpretation on arbitrary inputs must still differ.
    for (from, to, location) in [
        ("??", "||", "defaultThree"),
        ("b === b", "b === x", "compare"),
    ] {
        let changed = source.replace(from, to);
        let error = proof::prove(&work, &program, &changed)
            .err()
            .expect("different function under the same signature")
            .to_string();
        assert!(error.contains("rfl") && error.contains(location), "{error}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn array_and_union_counterexamples_are_source_witnesses() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let source = include_str!("../../../proofs/evaluation.ts");
    let program = program::translate(source)?;
    let report = proof::prove(&temp.path().canonicalize()?, &program, source)?;
    assert!(report.translated.is_empty());
    assert_eq!(report.failures, 5);
    assert_eq!(
        report.messages,
        [
            "defaulted: counterexample (0n), postcondition false",
            "first: counterexample ([]), index out of bounds in implementation",
            "safeFirst: counterexample ([]), index out of bounds in contract",
            "containsNaN: counterexample ([NaN]), postcondition false",
            "eagerInitializer: counterexample (0n), division or remainder by zero in implementation",
        ]
    );
    for i in 0..report.failures {
        assert!(report.certificate.contains(&format!(
            "theorem source_cause{i} : Source.Scalar.Counterexample"
        )));
    }
    Ok(())
}

#[test]
fn local_annotations_determine_initializer_types() -> Result<()> {
    let source = include_str!("../../../proofs/annotated.ts");
    let p = program::translate(source)?;
    assert_eq!(p.claims.len(), 3);
    assert_eq!(p.records.len(), 1);
    assert_eq!(p.labels.len(), 1);
    assert_eq!(
        program::translate(&source.replace("const matches", "let matches"))?.definitions,
        p.definitions
    );
    assert!(p.definitions.contains("Term.restrictText"));
    for changed in [
        source.replace("delta: (bigint)", "delta: number"),
        source.replace("order: Order", "order: Unknown"),
        source.replace("pair: readonly number[]", "pair: readonly string[]"),
        source.replace("readonly low: bigint", "readonly low: string"),
        source.replace("const matches", "var matches"),
    ] {
        assert!(program::translate(&changed).is_err(), "{changed}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn equivalence_binds_both_source_files_and_matching_names() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let old = ROOT.join("proofs/unique.ts");
    let new = ROOT.join("proofs/versions/refactor.ts");
    let cert = work.join("EquivalentCertificate.lean");
    assert_eq!(
        compare_files(proof::Relation::Equivalent, &old, &new, Some(&cert), None)?,
        ExitCode::SUCCESS
    );
    let verified = fs::read_to_string(&cert)?;
    assert!(verified.contains("#print axioms Original.source_typed\n"));
    assert!(verified.contains("#print axioms Replacement.source_typed\n"));
    assert!(verified.contains("#print axioms source_replacement\n"));
    assert!(verified.contains("#print axioms source_preserves_client\n"));
    assert!(!verified.contains("probeDifferent"));
    let module = work.join("EquivalentCertificate.olean");
    lean(
        &work,
        &cert,
        &[
            &format!("--root={}", work.display()),
            "-o",
            module.to_str().unwrap(),
        ],
    )?;
    let output = lean(&work, &ROOT.join("proofs/examples/Dispatch.lean"), &[])?;
    assert!(output.lines().map(proof::audited_theorem).eq([
        Some("Example.dispatch_text"),
        Some("Example.dispatch_bigint")
    ]));
    assert_eq!(
        compare_files(proof::Relation::Equivalent, &old, &new, None, Some(&cert))?,
        ExitCode::SUCCESS
    );
    let renamed = work.join("renamed.ts");
    fs::write(
        &renamed,
        format!("{}\n// new snapshot\n", fs::read_to_string(&new)?),
    )?;
    assert!(compare_files(
        proof::Relation::Equivalent,
        &old,
        &renamed,
        None,
        Some(&cert)
    )
    .unwrap_err()
    .to_string()
    .contains("certificate differs"));
    // The arithmetic proofs still hold. Changing which function is
    // matched must be caught by the independent name and coverage proof.
    let links = verified.find("def links : List Link").unwrap();
    let changed = verified[..links].to_owned()
        + &verified[links..].replacen("[110, 101, 120, 116]", "[110, 101, 120, 117]", 1);
    assert_ne!(verified, changed);
    let forged = work.join("Renamed.lean");
    fs::write(&forged, changed)?;
    let errors = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(errors.contains("Covers"), "{errors}");
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn difference_requires_an_actual_changed_result() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let old = ROOT.join("proofs/versions/preserveZero.ts");
    let new = ROOT.join("proofs/versions/eraseSign.ts");
    let cert = work.join("Sign.lean");
    assert_eq!(
        compare_files(proof::Relation::Equivalent, &old, &new, Some(&cert), None)?,
        ExitCode::FAILURE
    );
    let proof = fs::read_to_string(&cert)?;
    assert!(proof.contains("#print axioms result_difference\n"));
    assert!(proof.contains("theorem source_different : ¬ Source.Equivalent"));
    let start = proof.find("theorem result_difference").unwrap();
    let changed =
        proof[..start].to_owned() + &proof[start..].replace("JSNumber.negZero", "(JSNumber.ord 0)");
    assert_ne!(proof, changed);
    let forged = work.join("WrongInput.lean");
    fs::write(&forged, changed)?;
    let error = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(
        error.contains("unsolved goals") || error.contains("dependent elimination"),
        "{error}"
    );
    Ok(())
}

#[test]
fn counted_loops_require_a_unit_step_and_a_scoped_index() {
    let source = include_str!("../../../proofs/indexLoops.ts");
    let program = program::translate(source).unwrap();
    assert_eq!(
        program
            .operational_loops
            .keys()
            .copied()
            .collect::<Vec<_>>(),
        [0, 3, 4, 6, 8, 10]
    );
    for (before, after) in [
        ("let i = 0", "let i = 1"),
        ("let i = 0", "let i = 0.1"),
        ("let i = 0", "var i = 0"),
        ("i < xs.length", "i <= xs.length"),
        ("i < xs.length", "i < xs.length - 1"),
        ("i < xs.length", "i < other.length"),
        ("i < xs.length", "j < xs.length"),
        ("i < xs.length", "i < xs.size"),
        ("i++", "i--"),
        ("i++", "j++"),
        ("i++", "i += 2"),
        ("i++", "i = 1 + i"),
        ("i++", "i = j + 1"),
        ("i++", "i += 1.5"),
        ("i++", ""),
        ("xs[i]", "xs[i + 1n]"),
        ("xs[i]", "xs[unknown]"),
        ("xs[i]", "xs[j]"),
        ("xs[i]", "BigInt(j)"),
        ("xs[i]", "other[i]"),
        ("amount += xs[i]", "xs[i] += amount"),
        ("amount += xs[i]", "amount += xs[i]; ++i"),
        (
            "let i = 0; i < xs.length; i++",
            "let amount = 0; amount < xs.length; amount++",
        ),
        (
            "let i = 0; i < xs.length; i++",
            "let xs = 0; xs < xs.length; xs++",
        ),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(changed, source);
        assert!(
            program::translate(&changed).is_err(),
            "unexpectedly accepted {after}"
        );
    }
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn counted_loop_counter_and_update_are_checked_in_lean() -> Result<()> {
    let source = include_str!("../../../proofs/indexLoops.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let snapshot = work.join("loop.ts");
    fs::write(&snapshot, source)?;
    typecheck(&compiler(), &snapshot)?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert!(report.translated.is_empty());
    assert_eq!(report.failures, 0);
    assert_eq!(report.totality, Some(proof::Summary::default()));
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    for id in program.operational_loops.keys() {
        assert!(report
            .certificate
            .contains(&format!("#print axioms indexed{id}\n")));
    }
    for (before, after) in [
        ("i++", "i += i"),
        ("xs[i]", "xs[k]"),
        ("amount += xs[i]", "amount -= xs[i]"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(changed, source);
        // Hold the Rust term fixed. A wrong header must prevent direct
        // interpretation. A different update must fail interpreter equality.
        let err = proof::verify(&work, &program, &changed, Mode::Exact)
            .err()
            .expect("an altered loop must not keep the original proof")
            .to_string();
        assert!(
            err.contains("direct source verification")
                || err.contains("unverified TypeScript declaration"),
            "{err}"
        );
    }
    Ok(())
}

#[test]
fn loop_steps_only_write_the_accumulator() {
    let source = include_str!("../../../proofs/loopSteps.ts");
    let program = program::translate(source).unwrap();
    assert_eq!(program.claims.len(), 4);
    assert_eq!(
        program
            .operational_loops
            .keys()
            .copied()
            .collect::<Vec<_>>(),
        [0, 2]
    );
    for (before, after) in [
        ("const old", "let old"),
        ("const old", "const i"),
        ("const old", "const balance"),
        ("const old", "const deltas"),
        ("const old", "const initial"),
        ("const old", "const Object"),
        ("balance += deltas[i]", "old += deltas[i]"),
        ("balance *= 2n", "deltas[i] *= 2n"),
        ("balance *= 2n", "balance ||= true"),
        ("balance *= 2n", "balance /= true"),
        ("balance -= old", "initial -= old"),
        ("balance -= old", "balance -= later; const later = old"),
        ("balance -= old", "const another = 0n"),
        ("balance -= old", "continue skip"),
        ("continue;", "break;"),
        ("continue;", "continue outer;"),
        ("continue;", "x = 2n;"),
        ("const offset", "const x"),
        ("const offset", "const i"),
        ("const offset", "const xs"),
        ("q /= x", "q /= xs[i + true]"),
        ("found ||= x === 0n", "found ||= x"),
        ("n %= 97n", "n ^= 97"),
        ("n %= 97n", "n >>>= 1n"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(source, changed);
        assert!(
            program::translate(&changed).is_err(),
            "unexpectedly accepted {after}"
        );
    }

    for op in ["&=", "|=", "^=", "**=", "<<=", ">>="] {
        let changed = source.replacen("n %= 97n", &format!("n {op} 97n"), 1);
        assert_ne!(source, changed);
        assert!(program::translate(&changed).is_ok(), "{op}");
    }

    let guarded = include_str!("../../../proofs/conditionalLoops.ts");
    for (before, after) in [
        ("continue;", "continue loop;"),
        ("continue;", "count = 7n;"),
        ("continue;", "return count;"),
        ("continue;", "{ continue; count = 0n; }"),
        ("count +=", "other +="),
        ("total += value", "initial += value"),
        ("total += value", "total += value; return total"),
        ("best = xs[k]", "continue"),
        ("best = xs[k]", "xs[k] = best"),
    ] {
        let changed = guarded.replacen(before, after, 1);
        assert_ne!(guarded, changed);
        assert!(
            program::translate(&changed).is_err(),
            "unexpectedly accepted {after}"
        );
    }
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn intermediate_loop_writes_are_visible_in_the_source_proof() -> Result<()> {
    let source = include_str!("../../../proofs/loopSteps.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert_eq!(report.failures, 0);
    assert_eq!(report.unknown, 0);
    assert!(report.translated.is_empty());
    assert_eq!(report.totality, Some(proof::Summary::default()));
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    // Keep both the Rust interpretation and the literal tables fixed.
    // Reordering operations, or taking a different branch for zero,
    // must invalidate the direct source proof.
    let changed = source
        .replace(
            "balance += deltas[i];\n        balance *= 2n;",
            "balance *= 2n;\n        balance += deltas[i];",
        )
        .replacen("x === 0n", "x !== 0n", 1);
    let err = proof::verify(&work, &program, &changed, Mode::Exact)
        .err()
        .expect("a different sequence must not keep the proof")
        .to_string();
    assert!(err.contains("adjust") && err.contains("divisions"), "{err}");
    Ok(())
}

#[test]
fn early_returns_have_distinct_success_and_fallback_scopes() {
    let source = include_str!("../../../proofs/earlyReturn.ts");
    let program = program::translate(source).unwrap();
    use program::Loop::{Counted, ForOf};
    assert_eq!(
        program.operational_loops,
        [(0, Counted(0)), (2, ForOf), (4, ForOf), (6, Counted(0))]
            .into_iter()
            .collect()
    );
    for (before, after) in [
        ("++i", "--i"),
        ("i < xs.length", "i <= xs.length"),
        ("xs[i] === needle", "i === 0"),
        ("xs[i] === needle", "xs[i + 1] === needle"),
        ("xs[i] === needle", "xs[i] === other"),
        ("return i;", "break;"),
        ("return i;", "continue;"),
        ("return i;", "return i; else return 0;"),
        ("return i;", "{ i++; return i; }"),
        ("return -1;", "return i;"),
        ("return -1;", "return xs[i];"),
        ("return -1;", ""),
        ("const x of xs", "let x of xs"),
        ("const x of xs", "const xs of xs"),
        ("const x of xs", "const min of xs"),
        ("const x of xs", "const Object of xs"),
        ("const x of xs", "const x of other"),
        ("return undefined;", "return x;"),
        ("return undefined;", "return undefined; return 1n;"),
        ("x => x > min", "(x, i, array) => x > min"),
        ("x => x > min", "min => min >= 0n"),
        ("x => x > min", "x => above(min, xs) !== undefined"),
        ("x => x > min", "async x => x > min"),
        ("x => x > min", "x => { return x > min; }"),
        ("x => x > min", "x => x > min, xs"),
        ("xs.findIndex(", "xs.findIndex?.("),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(changed, source);
        assert!(
            program::translate(&changed).is_err(),
            "unexpectedly accepted {after}"
        );
    }
    let indexed = source.replacen("x => x > min", "(x, i) => x > min", 1);
    assert!(program::translate(&indexed).is_ok());
    let native = include_str!("../../../proofs/versions/queries.ts");
    assert!(program::translate(native)
        .unwrap()
        .operational_loops
        .is_empty());
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn early_return_uses_the_checked_first_match_and_outer_fallback() -> Result<()> {
    let source = include_str!("../../../proofs/earlyReturn.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert!(report.translated.is_empty());
    for theorem in ["indexed0", "early2", "early4", "indexed6"] {
        assert!(report
            .certificate
            .contains(&format!("#print axioms {theorem}\n")));
    }
    // Holding the translated terms fixed must detect each of these changes.
    let different = source
        .replacen("return i;", "return -i;", 1)
        .replacen("x > min", "x >= min", 1)
        .replacen("return false;", "return true;", 1);
    let error = proof::verify(&work, &program, &different, Mode::Exact)
        .err()
        .expect("modified search was accepted")
        .to_string();
    for name in ["position", "above", "contains"] {
        assert!(error.contains(name), "{error}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn maximum_text_is_checked_in_calls_loops_and_contracts() -> Result<()> {
    let source = include_str!("../../../proofs/textLimit.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!((report.failures, report.unknown), (7, 0));
    assert!(report.translated.is_empty());
    let cert = &report.certificate;
    assert_eq!(cert.matches("#print axioms source_cause").count(), 7);
    assert!(!cert.contains("trace \"textPost"));
    assert!(cert.contains("Term.failed_post (src6"));
    assert!(cert.contains("Term.failed_body (src4"));
    assert!(report.messages[3].ends_with("length limit in contract"));
    assert!(report.messages[6].contains("([{ code: string(length 9007199254740991)"));
    let forged = work.join("ChangedCause.lean");
    let changed = cert.replace(
        "6 7 inputs (.contract .textCapacity) := by",
        "6 7 inputs (.implementation .textCapacity) := by",
    );
    assert_ne!(cert, &changed);
    fs::write(&forged, changed)?;
    let error = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(error.contains("mismatch"), "{error}");
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn maximum_candidates_refute_only_specification_totality() -> Result<()> {
    let source = include_str!("../../../proofs/partialLimits.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::verify(&work, &program::translate(source)?, source, Mode::Exact)?;
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    assert_eq!(
        report.totality,
        Some(proof::Summary {
            refuted: 3,
            unknown: 0
        })
    );
    assert!(report.messages[0].contains("(\"\", string(length 9007199254740991))"));
    assert!(report.messages[1].contains("(array(length 4294967295))"));
    assert!(report.messages[2].contains("(string(length 9007199254740991), \"\")"));
    let cert = &report.certificate;
    assert!(!cert.contains("trace \"boundaryPost"));
    assert!(cert.contains("#print axioms source_native\n"));
    assert!(cert.contains("#print axioms source_native_clients"));
    assert!(cert.contains("#print axioms source_unique"));
    assert!(cert.contains("#print axioms source_not_total"));
    assert_eq!(cert.matches("#print axioms partialPost").count(), 3);
    let client = work.join("WrongCandidate.lean");
    fs::write(
        &client,
        format!(
            "{cert}\n{}",
            r#"
open Source.Scalar
theorem wrong_candidate : ∃ xs actual candidate,
    Inputs [.str] xs ∧ Inputs [.str] [actual] ∧ Inputs [.str] [candidate] ∧
    Returns sourceText declarations 0 1 xs actual ∧
    PostFault sourceText declarations 1 (xs ++ [candidate]) .textCapacity ∧ actual ≠ candidate :=
  partialPost0.different (source_typed_results (i := 0) (j := 1) (by decide +kernel)) signature0.1
#print axioms wrong_candidate
"#
        ),
    )?;
    let output = lean(&work, &client, &[])?;
    assert_eq!(
        output.lines().last().and_then(proof::audited_theorem),
        Some("wrong_candidate")
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn maximum_payloads_can_break_uniqueness_without_causing_a_fault() -> Result<()> {
    let source = include_str!("../../../proofs/ambiguousLimits.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::verify(&work, &program::translate(source)?, source, Mode::Exact)?;
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert_eq!(report.totality, Some(proof::Summary::default()));
    assert_eq!(
        report.uniqueness,
        Some(proof::Summary {
            refuted: 3,
            unknown: 0
        })
    );
    assert!(report.messages[0].contains("both \"\" and string(length 9007199254740991)"));
    assert!(report.messages[1].contains("both [] and array(length 4294967295)"));
    assert!(report.messages[2]
        .contains("(string(length 9007199254740991)) accepts both false and true"));
    let cert = &report.certificate;
    assert!(!cert.contains("trace \"boundaryUnique"));
    assert!(cert.contains("#print axioms source_total\n"));
    assert!(cert.contains("#print axioms source_not_unique\n"));
    assert_eq!(cert.matches("#print axioms ambiguous").count(), 3);
    let client = work.join("ExtraAnswer.lean");
    fs::write(
        &client,
        format!(
            "{cert}\n{}",
            r#"
open Source.Scalar
theorem extra_answer : ∃ args v w, Returns sourceText declarations 2 3 args v ∧
    Ambiguous sourceText declarations 2 3 args v w ∧
    invoke sourceText declarations 2 args ≠ some (.ok w) :=
  ambiguous1.unreachable (source_typed_results (i := 2) (j := 3) (by decide +kernel))
#print axioms extra_answer
"#
        ),
    )?;
    let output = lean(&work, &client, &[])?;
    assert_eq!(
        output.lines().last().and_then(proof::audited_theorem),
        Some("extra_answer")
    );
    Ok(())
}

#[test]
fn inline_callbacks_bind_elements_and_capture_outer_values() -> Result<()> {
    let source = include_str!("../../../proofs/inline.ts");
    let program = program::translate(source)?;
    assert_eq!(program.claims.len(), 5);
    assert!(program.definitions.contains("Term.filterList"));
    assert!(program.definitions.contains("Term.mapList"));
    for bad in [
        "xs.map(delta => delta + delta)",
        "xs.map(x => translate(delta, xs))",
        "xs.map(x => translate_ensures(delta, xs, xs))",
        "xs.map(x => { throw x; })",
        "xs.map((x = 0n) => x)",
        "xs.map(x => x, delta)",
        "xs.map(x => x++)",
        "xs.map(async x => x)",
    ] {
        let changed = source.replacen("xs.map(x => x + delta)", bad, 1);
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err(), "{bad}");
    }
    let spec = source.replace(
        "xs.filter(x => low <= x)",
        "xs.filter(x => bounded(x, xs).length > 0)",
    );
    assert!(program::translate(&spec).is_err());
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn inline_transformations_preserve_eagerness_and_fault_location() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = include_str!("../../../proofs/inlineFaults.ts");
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!((report.failures, report.unknown), (4, 0));
    assert!(report.translated.is_empty());
    assert!(report.messages[0].ends_with("zero in implementation"));
    assert!(report.messages[1].ends_with("zero in implementation"));
    assert!(report.messages[2].ends_with("zero in contract"));
    assert!(report.messages[3].ends_with("postcondition false"));
    let client = work.join("Eager.lean");
    fs::write(
        &client,
        format!(
            "{}\n{}",
            report.certificate,
            r#"
open Source.Scalar
theorem late_failure : Counterexample sourceText declarations 0 1
    [.array .big [1, 0]] (.implementation .divisor) := by
  refine implementation_fault signature0.1 signature0.2 (.array _ (by decide +kernel) .nil) ?_
  rw [evaluation0]
  decide +kernel
#print axioms late_failure
"#
        ),
    )?;
    let output = lean(&work, &client, &[])?;
    assert_eq!(
        output.lines().last().and_then(proof::audited_theorem),
        Some("late_failure")
    );
    Ok(())
}

#[test]
fn callback_positions_have_distinct_lexical_bindings() -> Result<()> {
    let source = include_str!("../../../proofs/positions.ts");
    let program = program::translate(source)?;
    for part in [
        "Term.mapIndexed",
        "JSNumber.fromBig (Int.ofNat pos",
        "Term.ret (Int.ofNat pos",
        "Term.atIndex (Term.ret v1) pos",
    ] {
        assert!(program.definitions.contains(part), "{part}");
    }
    for bad in [
        "(s, s) => s",
        "(s, xs) => xs",
        "(s, positions) => 0",
        "(s, Number) => 0",
        "(s, ...i) => 0",
        "(s, i = 0) => i",
        "(s, i) => ++i",
        "(s, i) => xs.some((x, i) => true) ? i : 0",
    ] {
        let changed = source.replacen("(s, i) => i", bad, 1);
        assert_ne!(source, changed);
        assert!(program::translate(&changed).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn callback_index_must_come_from_the_source() -> Result<()> {
    let source = include_str!("../../../proofs/positions.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert!(report.translated.is_empty());
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    assert_eq!(report.totality, Some(proof::Summary::default()));
    let cert = report.certificate;
    assert!(cert.contains("#print axioms source_decision"));
    // Check the source equality for weighted independently of the subsequent
    // postcondition proof. A shifted position changes the BigInt conversion.
    let (prefix, _) = cert.split_once("theorem interpret3 ").unwrap();
    let changed = prefix.replacen(
        "Term.ret (Int.ofNat pos1)",
        "Term.ret (Int.ofNat (pos1 + 1))",
        1,
    );
    assert_ne!(prefix, changed);
    let forged = work.join("ChangedIndex.lean");
    fs::write(&forged, changed)?;
    let error = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(
        error.contains("rfl") || error.contains("mismatch"),
        "{error}"
    );
    Ok(())
}

#[test]
fn reducers_bind_distinct_locals_and_require_an_initial_state() -> Result<()> {
    let source = include_str!("../../../proofs/inlineReduce.ts");
    let program = program::translate(source)?;
    assert_eq!(program.claims.len(), 4);
    assert!(program.definitions.contains("Term.reduce"));
    for invalid in [
        "xs.reduce((a, x) => a + x)",
        "xs.reduce(a => a, 0n)",
        "xs.reduce((a, a) => a, 0n)",
        "xs.reduce((xs, x) => x, 0n)",
        "xs.reduce((sum, x) => sum + x, 0n)",
        "xs.reduce((a, x: bigint) => x + a, 0n)",
        "xs.reduce((a, [x]) => x, 0n)",
        "xs.reduce((a = 0n, x) => x, 0n)",
        "xs.reduce((a, x) => x > a, 0n)",
        "xs.reduce(async (a, x) => a + x, 0n)",
        "xs.reduce((a, x) => { a += x; return a; }, 0n)",
        "xs.reduce((a, x) => a + x, 0n, 1n)",
    ] {
        let changed = source.replacen("xs.reduce((acc, x) => x + acc, 0n)", invalid, 1);
        assert_ne!(source, changed);
        assert!(program::translate(&changed).is_err(), "{invalid}");
    }
    let spec = source.replace("sumOfProducts + scale * value", "sum(xs)");
    assert_ne!(source, spec);
    assert!(program::translate(&spec).is_err());
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn reduce_evaluates_the_receiver_then_the_seed_then_the_callback() -> Result<()> {
    let source = include_str!("../../../proofs/reduceFaults.ts");
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let report = proof::prove(&work, &program::translate(source)?, source)?;
    assert_eq!((report.failures, report.unknown), (4, 0));
    assert!(report.translated.is_empty());
    assert!(report.messages[0].contains("([]), index out of bounds in implementation"));
    assert!(report.messages[1].contains("([]), index out of bounds in implementation"));
    assert!(report.messages[2].ends_with("zero in implementation"));
    assert!(report.messages[3].ends_with("zero in contract"));
    // On [0n] both the receiver and xs[1] fail. Prove which fault is observed.
    let client = work.join("Receiver.lean");
    fs::write(
        &client,
        format!(
            "{}\n{}",
            report.certificate,
            r#"
open Source.Scalar
theorem receiver_first : Counterexample sourceText declarations 2 3
    [.array .big [0]] (.implementation .divisor) := by
  refine implementation_fault signature1.1 signature1.2 (.array _ (by decide +kernel) .nil) ?_
  rw [evaluation1]
  decide +kernel
#print axioms receiver_first
"#
        ),
    )?;
    let output = lean(&work, &client, &[])?;
    assert_eq!(
        output.lines().last().and_then(proof::audited_theorem),
        Some("receiver_first")
    );
    Ok(())
}

#[test]
fn indexed_reducers_scope_the_position_and_require_a_number() -> Result<()> {
    let source = include_str!("../../../proofs/indexedReduce.ts");
    let program = program::translate(source)?;
    assert_eq!(program.claims.len(), 4);
    assert!(program.definitions.contains("Term.reduceIndexed"));
    assert!(program
        .definitions
        .contains("Term.atIndex (Term.ret v1) pos"));
    assert!(program.folds.is_empty());
    for invalid in [
        "(sum, value, sum) => sum",
        "(sum, value, value) => value",
        "(sum, value, xs) => sum",
        "(sum, value, Number) => sum",
        "(sum, value, i = 0) => sum",
        "(sum, value, i: number) => sum",
        "(sum, value, i) => sum + i",
        "(sum, value, i) => xs.reduce((s, x, i) => s + x, sum)",
    ] {
        let changed = source.replacen("(sum, value, i) => sum + value * BigInt(i)", invalid, 1);
        assert_ne!(source, changed);
        assert!(program::translate(&changed).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn refinement_preserves_old_client_proofs_with_added_helpers() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let old = ROOT.join("proofs/versions/bounded.ts");
    let new = ROOT.join("proofs/versions/increment.ts");
    let cert = work.join("RefinementCertificate.lean");
    let mode = proof::Relation::Refinement;
    assert_eq!(
        compare_files(mode, &old, &new, Some(&cert), None)?,
        ExitCode::SUCCESS
    );
    let text = fs::read_to_string(&cert)?;
    for theorem in [
        "Original.source_typed",
        "Replacement.source_typed",
        "links_cover",
        "retain0",
        "retain1",
        "source_refines",
        "source_trace_subset",
        "source_reuses_proofs",
        "source_refined_results",
    ] {
        assert!(text.contains(&format!("#print axioms {theorem}\n")));
    }
    assert!(!text.contains("probeRefinement"));
    assert!(!text.contains("theorem source_equivalent :"));
    let module = work.join("RefinementCertificate.olean");
    lean(
        &work,
        &cert,
        &[
            &format!("--root={}", work.display()),
            "-o",
            module.to_str().unwrap(),
        ],
    )?;
    let output = lean(&work, &ROOT.join("proofs/examples/Advances.lean"), &[])?;
    assert!(output.lines().map(proof::audited_theorem).eq([
        Some("Example.original"),
        Some("Example.transferred"),
        Some("Example.result")
    ]));
    let output = lean(&work, &ROOT.join("proofs/examples/Until.lean"), &[])?;
    assert!(output.lines().map(proof::audited_theorem).eq([
        Some("Example.Until.intermediate"),
        Some("Example.Until.original"),
        Some("Example.Until.transferred"),
        Some("Example.Until.result"),
        Some("Example.Until.exact_calls"),
    ]));
    assert_eq!(
        compare_files(mode, &old, &new, None, Some(&cert))?,
        ExitCode::SUCCESS
    );
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn a_new_candidate_must_really_break_the_previous_specification() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let old = ROOT.join("proofs/partialSpec.ts");
    let new = ROOT.join("proofs/versions/relaxed.ts");
    let cert = work.join("Weakened.lean");
    assert_eq!(
        compare_files(proof::Relation::Refinement, &old, &new, Some(&cert), None)?,
        ExitCode::FAILURE
    );
    let text = fs::read_to_string(cert)?;
    assert!(text.contains("#print axioms contract_difference\n"));
    assert!(text.contains("#print axioms lost_client_property\n"));
    assert!(text.contains("theorem source_not_refined : ¬ Source.Refines"));
    // The original contract faults on the proposed candidate. A claim
    // that it returned false must fail even though it still rejects it.
    let start = text.find("theorem contract_difference").unwrap();
    let changed = text[..start].to_owned() + &text[start..].replacen("(.fault .divisor)", ".no", 1);
    assert_ne!(text, changed);
    let forged = work.join("WrongReason.lean");
    fs::write(&forged, changed)?;
    let error = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(
        error.contains("decide") || error.contains("false"),
        "{error}"
    );
    Ok(())
}

mod array_membership;
mod code_point;
mod emission;
mod execution;
mod last_index;
mod lexical;
mod loops;
mod projects;
mod runtime;
mod text_search;
mod text_unit;
