//! String methods need an absolute position and preserve UTF-16 code units.
use super::*;

const GOOD: &str = include_str!("../../../../proofs/textUnit.ts");
const BAD: &str = include_str!("../../../../proofs/textUnitFaults.ts");

#[test]
fn string_unit_reads_preserve_the_receiver_and_position() -> Result<()> {
    let program = program::translate(GOOD)?;
    assert_eq!(program.claims.len(), 9);
    for method in ["charAt", "charCodeAt"] {
        let term = format!("(Term.binary (Term.ret v0) (Term.ret v1) JSText.{method})");
        assert!(program.definitions.contains(&term), "{term}");
    }
    assert_eq!(program::translate(BAD)?.claims.len(), 5);
    Ok(())
}

#[test]
fn string_unit_calls_follow_the_strict_library_signatures() -> Result<()> {
    for (method, result) in [("charAt", "string"), ("charCodeAt", "number")] {
        let source = |call: &str| {
            format!(
                "function f(s: string, n: number, a: readonly string[]): {result} {{ return {call}; }}
                 function f_ensures(s: string, n: number, a: readonly string[], r: {result}): boolean {{ return true; }}"
            )
        };
        for argument in ["n", "0", "-0", "1.5", "-1", "0 / 0", "1 / 0"] {
            program::translate(&source(&format!("s.{method}({argument})")))?;
        }
        let guarded = program::translate(&source(&format!("s.{method}?.(n)")))?;
        let direct = program::translate(&source(&format!("s.{method}(n)")))?;
        assert_eq!(guarded.definitions, direct.definitions);
        // JS accepts an omitted argument, but both lib.es5.d.ts signatures
        // require exactly one number in a strict TypeScript module.
        for call in [
            format!("s.{method}()"),
            format!("s.{method}(undefined)"),
            format!("s.{method}(null)"),
            format!("s.{method}('0')"),
            format!("s.{method}(false)"),
            format!("s.{method}(0n)"),
            format!("s.{method}(n, n)"),
            format!("s.{method}?.(false)"),
            format!("s['{method}']?.(n)"),
            format!("s.{method}(...a)"),
            format!("a.{method}(n)"),
            format!("n.{method}(n)"),
        ] {
            assert!(program::translate(&source(&call)).is_err(), "{call}");
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn source_string_unit_checks_the_actual_position() -> Result<()> {
    let source = "function f(s: string, i: number, j: number): number {
        return s.charCodeAt(i);
    }
    function f_ensures(s: string, i: number, j: number, r: number): boolean {
        return true;
    }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    // The postcondition still holds after changing the position. Keep the
    // original Rust term so interpreter equality itself must catch the edit.
    let changed = source.replace("charCodeAt(i)", "charCodeAt(j)");
    let message = proof::prove(&work, &program, &changed)
        .err()
        .expect("changed position was accepted")
        .to_string();
    assert!(
        message.contains("rfl") && message.contains("f_ensures"),
        "{message}"
    );
    Ok(())
}
