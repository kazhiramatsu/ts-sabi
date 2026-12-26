//! UTF-16 string search uses a string needle and an absolute start.
use super::*;

const GOOD: &str = include_str!("../../../../proofs/textSearch.ts");
const BAD: &str = include_str!("../../../../proofs/textSearchFaults.ts");

#[test]
fn text_search_preserves_the_receiver_needle_and_position() -> Result<()> {
    let program = program::translate(GOOD)?;
    assert_eq!(program.claims.len(), 8);
    for op in ["textIncludes", "textIndexOf"] {
        let term = format!(
            "Term.{op} (Term.ret v0) (Term.ret v1) (Term.unary (Term.ret v2) JSNumber.offset)"
        );
        assert!(program.definitions.contains(&term), "{term}");
    }
    for term in [
        "Term.textIndexOf (Term.ret v0) (Term.ret v1) (Term.ret (Offset.integer 0))",
        "(Term.unary (Term.ret Value.undef) (fun _ => (Offset.integer 0)))",
        "JSText.includes",
        "JSText.startsWith",
        "Offset.substring",
        "Term.toBig",
    ] {
        assert!(program.definitions.contains(term), "{term}");
    }
    assert!(!program.definitions.contains("Term.indexOfFrom"));
    assert_eq!(program::translate(BAD)?.claims.len(), 5);
    Ok(())
}

#[test]
fn text_boundary_uses_different_defaults_at_the_two_ends() -> Result<()> {
    let source = include_str!("../../../../proofs/textBoundary.ts");
    let program = program::translate(source)?;
    assert_eq!(program.claims.len(), 6);
    for (op, default) in [
        ("textStartsWith", "(Offset.integer 0)"),
        ("textEndsWith", "Offset.above"),
    ] {
        let term = format!(
            "Term.{op} (Term.ret v0) (Term.ret v1) (Term.unary (Term.ret Value.undef) (fun _ => {default}))"
        );
        assert!(program.definitions.contains(&term), "{term}");
    }
    assert!(program.definitions.contains("JSText.startsWith"));
    assert!(program.definitions.contains("JSText.endsWith"));
    let faults = include_str!("../../../../proofs/textBoundaryFaults.ts");
    assert_eq!(program::translate(faults)?.claims.len(), 5);
    Ok(())
}

#[test]
fn text_search_requires_a_string_and_an_optional_numeric_position() -> Result<()> {
    for (method, result) in [
        ("includes", "boolean"),
        ("indexOf", "number"),
        ("startsWith", "boolean"),
        ("endsWith", "boolean"),
    ] {
        let source = |args: &str| {
            format!(
                "function find(s: string, p: string, i: number): {result} {{
                     return s.{method}({args});
                 }}
                 function find_ensures(s: string, p: string, i: number, r: {result}): boolean {{
                     return true;
                 }}"
            )
        };
        for args in ["p", "p, i", "p, undefined", "p, -0", "p, 1.5", "''"] {
            program::translate(&source(args))?;
        }
        for args in [
            "",
            "p, i, i",
            "i",
            "undefined",
            "p, p",
            "p, 0n",
            "p, false",
            "p, null",
            "...p",
        ] {
            assert!(
                program::translate(&source(args)).is_err(),
                "{method}({args})"
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn text_search_cannot_swap_the_receiver_and_needle() -> Result<()> {
    // A weak postcondition holds either way. The independent source check
    // must still reject a translation that reverses the direction of search.
    let source = "function find(s: string, p: string, i: number): number {
        return s.indexOf(p, i);
    }
    function find_ensures(s: string, p: string, i: number, r: number): boolean {
        return true;
    }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let changed = source.replace("s.indexOf(p, i)", "p.indexOf(s, i)");
    let message = proof::prove(&work, &program, &changed)
        .err()
        .expect("inverted string search was accepted")
        .to_string();
    assert!(
        message.contains("rfl") && message.contains("find"),
        "{message}"
    );
    Ok(())
}
