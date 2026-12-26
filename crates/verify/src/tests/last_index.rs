//! Reverse string search has a distinct NaN rule and an inclusive upper limit.
use super::*;

const GOOD: &str = include_str!("../../../../proofs/lastIndex.ts");
const BAD: &str = include_str!("../../../../proofs/lastIndexFaults.ts");

#[test]
fn reverse_search_preserves_the_upper_bound_and_forward_search() -> Result<()> {
    let program = program::translate(GOOD)?;
    assert_eq!(program.claims.len(), 8);
    for bound in [
        "(Term.ret Offset.above)",
        "(Term.unary (Term.ret Value.undef) (fun _ => Offset.above))",
        "(Term.unary (Term.ret v2) JSNumber.lastOffset)",
    ] {
        let term = format!("Term.textLastIndexOf (Term.ret v0) (Term.ret v1) {bound}");
        assert!(program.definitions.contains(&term), "{term}");
    }
    // foundBy_ensures searches forward from zero on the original input.
    assert!(program
        .definitions
        .contains("Term.textIndexOf (Term.ret v0) (Term.ret v1) (Term.ret (Offset.integer 0))"));
    assert_eq!(program::translate(BAD)?.claims.len(), 5);
    Ok(())
}

#[test]
fn reverse_search_requires_a_string_and_an_optional_position() -> Result<()> {
    let source = |expr: &str| {
        format!(
            "function find(s: string, p: string, i: number): number {{ return {expr}; }}
             function find_ensures(s: string, p: string, i: number, r: number): boolean {{
                 return true;
             }}"
        )
    };
    for args in ["p", "p, undefined", "p, i", "p, -0", "p, -1 / 0", "'', 1.5"] {
        program::translate(&source(&format!("s.lastIndexOf({args})")))?;
    }
    let guarded = program::translate(&source("s.lastIndexOf?.(p)"))?;
    let direct = program::translate(&source("s.lastIndexOf(p)"))?;
    assert_eq!(guarded.definitions, direct.definitions);
    for expr in [
        "s.lastIndexOf()",
        "s.lastIndexOf(p, i, i)",
        "s.lastIndexOf(i)",
        "s.lastIndexOf(undefined)",
        "s.lastIndexOf(p, p)",
        "s.lastIndexOf(p, 0n)",
        "s.lastIndexOf(p, false)",
        "s.lastIndexOf(p, null)",
        "s.lastIndexOf(...p)",
        "s.lastIndexOf?.(p, false)",
        "s['lastIndexOf']?.(p)",
        "i.lastIndexOf(p)",
    ] {
        assert!(program::translate(&source(expr)).is_err(), "{expr}");
    }
    Ok(())
}

#[test]
#[ignore = "requires Lean"]
fn last_search_cannot_be_substituted_by_the_first() -> Result<()> {
    // Both calls would meet this contract. A changed direction still
    // has to be rejected when the translated expression stays fixed.
    let source = "function find(s: string, p: string, i: number): number {
        return s.lastIndexOf(p, i);
    }
    function find_ensures(s: string, p: string, i: number, r: number): boolean {
        return true;
    }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let changed = source.replace("lastIndexOf", "indexOf");
    let message = proof::prove(&work, &program, &changed)
        .err()
        .expect("swapped reverse and forward search")
        .to_string();
    assert!(
        message.contains("rfl") && message.contains("find"),
        "{message}"
    );
    Ok(())
}
