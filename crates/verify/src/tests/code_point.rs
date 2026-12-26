//! Code points are optional numbers, unlike charCodeAt's NaN sentinel.
use super::*;

#[test]
fn code_point_reads_are_number_or_undefined() -> Result<()> {
    let examples = program::translate(include_str!("../../../../proofs/codePoint.ts"))?;
    assert_eq!(examples.claims.len(), 8);
    let term = "(Term.binary (Term.ret v0) (Term.ret v1) JSText.codePointAt)";
    assert!(examples.definitions.contains(&format!(
        "Term.unary {term} (fun hit => match hit with | some v => Value.num v | none => Value.undef)"
    )));
    let faults = program::translate(include_str!("../../../../proofs/codePointFaults.ts"))?;
    assert_eq!(faults.claims.len(), 5);
    Ok(())
}

#[test]
fn code_point_at_requires_a_string_and_one_number() -> Result<()> {
    let source = |call: &str| {
        format!(
            "function f(s: string, i: number, a: readonly number[]): number | undefined {{ return {call}; }}
             function f_ensures(s: string, i: number, a: readonly number[], r: number | undefined): boolean {{ return true; }}"
        )
    };
    for argument in ["i", "0", "-0.75", "1 / 0", "0 / 0"] {
        program::translate(&source(&format!("s.codePointAt({argument})")))?;
    }
    let guarded = program::translate(&source("s.codePointAt?.(i)"))?;
    let direct = program::translate(&source("s.codePointAt(i)"))?;
    assert_eq!(guarded.definitions, direct.definitions);
    for call in [
        "s.codePointAt()",
        "s.codePointAt(undefined)",
        "s.codePointAt(null)",
        "s.codePointAt(true)",
        "s.codePointAt('1')",
        "s.codePointAt(0n)",
        "s.codePointAt(i, i)",
        "s.codePointAt?.(0n)",
        "s['codePointAt']?.(i)",
        "s.codePointAt(...a)",
        "i.codePointAt(i)",
        "a.codePointAt(i)",
    ] {
        assert!(program::translate(&source(call)).is_err(), "{call}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn code_point_read_rejects_changed_method() -> Result<()> {
    let source = "function f(s: string, i: number): number | undefined {
        return s.codePointAt(i);
    }
    function f_ensures(s: string, i: number, r: number | undefined): boolean {
        return true;
    }";
    let program = program::translate(source)?;
    let work = tempfile::tempdir()?;
    // Either expression meets the weak contract. The original proof must
    // not apply to a different reader of the same receiver and position.
    let changed = source.replace("codePointAt(i)", "charCodeAt(i)");
    program::translate(&changed)?;
    let message = proof::prove(&work.path().canonicalize()?, &program, &changed)
        .err()
        .expect("changed code point method was accepted")
        .to_string();
    assert!(
        message.contains("rfl") && message.contains("f_ensures"),
        "{message}"
    );
    Ok(())
}
