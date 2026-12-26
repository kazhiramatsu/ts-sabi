//! Dense array searches use different equality on NaN and evaluate both arguments.
use super::*;

const GOOD: &str = include_str!("../../../../proofs/arrayMembership.ts");
const BAD: &str = include_str!("../../../../proofs/arrayMembershipFaults.ts");

#[test]
fn array_search_preserves_the_comparison_and_start_expression() -> Result<()> {
    let program = program::translate(GOOD)?;
    assert_eq!(program.claims.len(), 7);
    for term in [
        "Term.includesFrom JSNumber.includes",
        "Term.indexOfFrom JSNumber.eq",
        "(Term.ret v1) (Term.unary (Term.ret v2) JSNumber.offset)",
        "(Term.unary (Term.ret Value.undef) (fun _ => (Offset.integer 0)))",
        "Term.findIndexWithIndex",
    ] {
        assert!(program.definitions.contains(term), "{term}");
    }
    assert_eq!(program::translate(BAD)?.claims.len(), 5);
    Ok(())
}

#[test]
fn array_search_enforces_arity_types_and_direct_calls() -> Result<()> {
    for (method, result) in [("includes", "boolean"), ("indexOf", "number")] {
        let source = |call: &str| {
            format!(
            "function f(xs: readonly bigint[], key: bigint, start: number): {result} {{ return xs.{call}; }}
             function f_ensures(xs: readonly bigint[], key: bigint, start: number, r: {result}): boolean {{ return true; }}"
        )
        };
        for args in ["key", "key, start", "key, undefined", "key, -1", "key, -0"] {
            program::translate(&source(&format!("{method}({args})")))?;
        }
        for call in [
            format!("{method}()"),
            format!("{method}(key, start, 1)"),
            format!("{method}(start, start)"),
            format!("{method}(key, key)"),
            format!("{method}(key, false)"),
            format!("{method}(key, '1')"),
            format!("{method}(key, null)"),
            format!("{method}?.(key, start)"),
            format!("{method}(...xs)"),
        ] {
            assert!(program::translate(&source(&call)).is_err(), "{call}");
        }
    }
    Ok(())
}

#[test]
fn array_search_rejects_structural_record_identity() {
    for expression in ["xs.includes(key, 0)", "xs.indexOf(key, 0) >= 0"] {
        let source = format!(
            "type Item = {{ readonly kind: 'item'; readonly id: bigint }} | {{ readonly kind: 'empty' }};
             function f(xs: readonly Item[], key: Item): boolean {{ return {expression}; }}
             function f_ensures(xs: readonly Item[], key: Item, r: boolean): boolean {{ return true; }}"
        );
        let error = program::translate(&source)
            .err()
            .expect("structural identity was accepted");
        assert!(error.contains("record identity"), "{error}");
    }
}

#[test]
#[ignore = "requires Lean"]
fn source_search_rejects_swapping_the_needle_and_offset() -> Result<()> {
    // Either body satisfies the contract. The source interpreter must still
    // distinguish two number arguments passed to the same native method.
    let source = "function find(xs: readonly number[], key: number, start: number): number {
        return xs.indexOf(key, start);
    }
    function find_ensures(xs: readonly number[], key: number, start: number, r: number): boolean {
        return true;
    }";
    let program = program::translate(source)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let changed = source.replace("indexOf(key, start)", "indexOf(start, key)");
    let message = proof::prove(&work, &program, &changed)
        .err()
        .expect("swapped arguments were accepted")
        .to_string();
    assert!(
        message.contains("rfl") && message.contains("find"),
        "{message}"
    );
    Ok(())
}
