//! Stateful array traversal, counter lifetime and checked loop witnesses.
use super::*;

#[test]
fn captures_use_the_actual_arguments_and_keep_the_iterator_scoped() -> Result<()> {
    use program::Loop::{Captured, Counted};
    let source = include_str!("../../../../proofs/capturedLoops.ts");
    let program = program::translate(source)?;
    assert!(program.folds.is_empty());
    assert_eq!(
        program.operational_loops.into_iter().collect::<Vec<_>>(),
        [
            (0, Captured),
            (2, Counted(0)),
            (4, Captured),
            (5, Counted(1)),
            (6, Counted(1)),
            (8, Captured),
            (10, Captured)
        ]
    );
    // A reference to an original argument must leave the closed fold rule,
    // even when the signature could otherwise use it.
    for (text, before, after, index) in [
        (
            include_str!("../../../../proofs/records.ts"),
            "balance = apply(balance, event);",
            "balance = initial;",
            4,
        ),
        (
            include_str!("../../../../proofs/records.ts"),
            "return result === expected;",
            "return true;",
            5,
        ),
        (
            include_str!("../../../../proofs/indexLoops.ts"),
            "xs[i]",
            "xs[0]",
            0,
        ),
        (
            include_str!("../../../../proofs/loopSteps.ts"),
            "balance -= old",
            "balance -= initial",
            0,
        ),
    ] {
        assert!(program::translate(text)?.folds.contains_key(&index));
        let changed = text.replacen(before, after, 1);
        assert_ne!(changed, text);
        assert!(
            !program::translate(&changed)?.folds.contains_key(&index),
            "{after}"
        );
    }
    for (before, after) in [
        ("sum += x * scale;", "scale += x;"),
        ("sum += x * scale;", "const offset = x; sum += offset;"),
        ("let sum = offset;", "let sum = x;"),
        ("return sum;", "return x;"),
        ("const divisor = values[i]", "const divisor = values[j]"),
        ("const divisor = values[i]", "const i = values[i]"),
        ("const divisor = values[i]", "const budget = values[i]"),
        ("return result === left;", "return result === divisor;"),
        ("return result === left;", "return result === values[i];"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err(), "accepted {after}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn captured_loop_parameters_are_checked_against_the_source() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = include_str!("../../../../proofs/capturedLoops.ts");
    let snapshot = work.join("loop.ts");
    fs::write(&snapshot, source)?;
    typecheck(&compiler(), &snapshot)?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert!(report.translated.is_empty());
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert_eq!(report.totality, Some(proof::Summary::default()));
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    for name in [
        "iterated0",
        "indexed2",
        "iterated4",
        "indexed5",
        "iterated10",
        "source_decision",
    ] {
        assert!(report
            .certificate
            .contains(&format!("#print axioms {name}\n")));
    }
    // Hold the original source fixed and substitute another argument of
    // exactly the same type in the generated loop.
    let start = report.certificate.find("def srcStep0 ").unwrap();
    let changed = report.certificate[..start].to_string()
        + &report.certificate[start..].replacen("(Term.ret v0)", "(Term.ret v2)", 1);
    assert_ne!(changed, report.certificate);
    let forged = work.join("WrongCapture.lean");
    fs::write(&forged, changed)?;
    let message = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(
        message.contains("rfl") || message.contains("reflexivity"),
        "{message}"
    );
    Ok(())
}

#[test]
fn a_counted_loop_exposes_the_counter_only_in_its_body() -> Result<()> {
    let source = include_str!("../../../../proofs/positionLoops.ts");
    let program = program::translate(source)?;
    assert_eq!(program.operational_loops.len(), 4);
    assert!(program.folds.is_empty());
    for term in [
        "Term.reduceIndexed",
        "Term.beforeLoop",
        "IndexLoop.start_positions",
        "Term.atIndex (Term.ret v1) loopPos",
    ] {
        assert!(program.definitions.contains(term), "{term}");
    }
    for (before, after) in [
        ("let sum = 0n", "let sum = BigInt(i)"),
        ("return sum;", "return sum + BigInt(i);"),
        ("BigInt(i)", "BigInt(j)"),
        ("sum += xs[i]", "i += xs[i]"),
        ("sum += xs[i]", "const i = 1; sum += xs[i]"),
        (
            "sum += xs[i]",
            "sum += xs.reduce((s,x,i) => s + BigInt(i), 0n)",
        ),
        ("return 0n;", "return ys[i];"),
        ("return total;", "return xs[i];"),
        ("i = i + 1", "i = i + 2"),
        ("i = i + 1", "i = total"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(source, changed);
        assert!(program::translate(&changed).is_err(), "accepted {after}");
    }
    let guarded = program::translate(include_str!("../../../../proofs/loopGuards.ts"))?;
    assert!(guarded.definitions.contains("IndexLoop.finish_positions"));
    assert!(guarded.definitions.contains("Term.beforeLoop_eq"));
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn indexed_loop_reads_are_bound_to_the_correct_array_in_lean() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let source = include_str!("../../../../proofs/positionLoops.ts");
    let snapshot = work.join("positions.ts");
    fs::write(&snapshot, source)?;
    typecheck(&compiler(), &snapshot)?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert!(report.translated.is_empty());
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert_eq!(report.uniqueness, Some(proof::Summary::default()));
    assert_eq!(report.totality, Some(proof::Summary::default()));
    for i in [0, 2, 4, 6] {
        assert!(report
            .certificate
            .contains(&format!("#print axioms indexed{i}\n")));
    }
    // Both arrays have the same length at this step. Reading the wrong
    // one is in bounds and type correct, but changes the dot product.
    let changed = report.certificate.replacen(
        "Term.atIndex (Term.ret v1) loopPos",
        "Term.atIndex (Term.ret v0) loopPos",
        1,
    );
    assert_ne!(changed, report.certificate);
    let forged = work.join("WrongArray.lean");
    fs::write(&forged, changed)?;
    let message = lean(&work, &forged, &[]).unwrap_err().to_string();
    assert!(
        message.contains("rfl") || message.contains("reflexivity"),
        "{message}"
    );
    Ok(())
}

#[test]
fn while_requires_progress_on_every_path() -> Result<()> {
    let source = include_str!("../../../../proofs/whileLoops.ts");
    let program = program::translate(source)?;
    assert_eq!(program.operational_loops.len(), 4);
    assert!(program
        .operational_loops
        .values()
        .all(|kind| *kind == program::Loop::While(0)));
    assert!(program.definitions.contains("WhileLoop.finish_positions"));
    let exits = program::translate(include_str!("../../../../proofs/whileExit.ts"))?;
    assert!(exits.definitions.contains("WhileLoop.finish_fold"));
    for (before, after) in [
        ("let i = 0", "const i = 0"),
        ("let i = 0", "let i = 1"),
        ("let i = 0", "let i = 0n"),
        ("let i = 0", "let other = 0"),
        ("i < xs.length", "i <= xs.length"),
        ("i < xs.length", "i < xs.length + 1"),
        ("i < xs.length", "i < xs.size"),
        ("i < xs.length", "i < ys.length"),
        ("i++;", ""),
        ("i++;", "i--;"),
        ("i++;", "i += 0;"),
        ("i++;", "i += 2;"),
        ("i++;", "other++;"),
        ("i++;", "i++; i++;"),
        ("i++;", "if (xs[i]) i++;"),
        ("sum += xs[i]", "if (i === 0) continue; sum += xs[i]"),
        (
            "sum += xs[i]",
            "const x = xs[i]; if (x) { continue; } sum += xs[i]",
        ),
        ("sum += xs[i]", "i = 0; sum += xs[i]"),
        ("count += 1n;", "continue;"),
        ("count += 1n;", "count += 1n; ++k;"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(changed, source);
        assert!(program::translate(&changed).is_err(), "accepted {after}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean and the release tsc-rs CLI"]
fn lean_rechecks_while_termination_and_the_final_counter() -> Result<()> {
    let source = r#"function f(xs: readonly bigint[]): bigint {
        let sum = 0n;
        let i = 0;
        while (i < xs.length) {
            sum += xs[i];
            i++;
        }
        return sum - BigInt(i);
    }
    function f_ensures(xs: readonly bigint[], r: bigint): boolean {
        return r === xs.reduce((total, x) => total + x, 0n) - BigInt(xs.length);
    }"#;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let snapshot = work.join("while.ts");
    fs::write(&snapshot, source)?;
    typecheck(&compiler(), &snapshot)?;
    let program = program::translate(source)?;
    let report = proof::verify(&work, &program, source, Mode::Exact)?;
    assert_eq!((report.failures, report.unknown), (0, 0));
    assert!(report.certificate.contains("#print axioms whileLoop0\n"));
    // Keep the translated expression fixed for each source mutation.
    for (before, after) in [
        ("i++;", "i += i;"),
        (
            "sum += xs[i];",
            "if (xs[i] === sum) continue; sum += xs[i];",
        ),
        ("BigInt(i)", "BigInt(xs[i])"),
    ] {
        let changed = source.replacen(before, after, 1);
        assert_ne!(changed, source);
        let message = proof::verify(&work, &program, &changed, Mode::Exact)
            .err()
            .expect("expected rejection of the modified while loop")
            .to_string();
        assert!(
            message.contains("direct source verification")
                || message.contains("unverified TypeScript declaration"),
            "{message}"
        );
    }
    Ok(())
}
