//! Compare these cases with the independent source judgments in LexicalTests.lean.
use super::*;

fn identity(separator: &str) -> String {
    format!(
        "export function id(x: bigint): bigint | undefined {{ return{separator} x; }}
         function id_ensures(x: bigint, result: bigint | undefined): boolean {{
             return result === x;
         }}"
    )
}

#[test]
fn a_line_terminator_after_return_starts_a_new_statement() -> Result<()> {
    // Both variants type-check. The declared result admits undefined, but
    // only the same-line return can establish this contract.
    program::translate(&identity("/*same line*/"))?;
    for separator in [
        "\n",
        "\r",
        "\r\n",
        "\u{2028}",
        "\u{2029}",
        "/*\n*/",
        "/*\u{2029}*/",
        "// hidden\n",
    ] {
        assert!(
            program::translate(&identity(separator)).is_err(),
            "{separator:?}"
        );
    }
    Ok(())
}

#[test]
fn non_null_assertion_and_loose_equality_are_two_operators() -> Result<()> {
    let source = "export function isPresent(x: bigint | null): boolean { return x!== null; }
        function isPresent_ensures(x: bigint | null, result: boolean): boolean {
            return result === (x !== null);
        }";
    let strict = program::translate(source)?.definitions;
    let loose = program::translate(&source.replace("x!==", "x =="))?.definitions;
    assert_ne!(strict, loose);
    for separator in [" ", "\t", "/*same line*/", "// hidden\n"] {
        // x! == null erases to x == null, the opposite of x !== null.
        let changed = source.replace("x!==", &format!("x!{separator}=="));
        assert_eq!(
            program::translate(&changed)?.definitions,
            loose,
            "{separator:?}"
        );
    }
    Ok(())
}

#[test]
fn prefix_decrement_is_not_double_negation() -> Result<()> {
    let source = "export function id(x: bigint): bigint { return --x; }
        function id_ensures(x: bigint, result: bigint): boolean { return result === x; }";
    assert!(program::translate(source).is_err());
    for separator in [" ", "/*gap*/", "\n"] {
        program::translate(&source.replace("--", &format!("-{separator}-")))?;
    }
    Ok(())
}

#[test]
fn negation_binds_before_a_guard_comparison() -> Result<()> {
    let source = "export function isBig(x: bigint | null): x is bigint {
        return !(x === null);
    }";
    program::translate(source)?;
    for invalid in ["!x === null", "!!x !== null"] {
        assert!(program::translate(&source.replace("!(x === null)", invalid)).is_err());
    }
    Ok(())
}

#[test]
fn an_executable_statement_cannot_hide_between_declarations() -> Result<()> {
    let valid = identity(" ");
    program::translate(&format!("type Value = bigint\n{valid}"))?;
    for changed in [
        format!("{{ function omitted(): never {{ throw 0; }} omitted(); }}\n{valid}"),
        format!("type Value = bigint\nthrow 0;\n{valid}"),
        valid.replace("function id_ensures", "throw 0;\nfunction id_ensures"),
        format!("{valid}\nthrow 0;"),
    ] {
        assert!(program::translate(&changed).is_err(), "{changed}");
    }
    Ok(())
}

#[test]
fn annotations_do_not_convert_values_or_prove_runtime_types() -> Result<()> {
    for body in [
        "x as bigint",
        "x!",
        "<bigint>x",
        "x as unknown as bigint",
        "x satisfies bigint",
    ] {
        let make = |expression: &str| {
            program::translate(&format!(
                "function f(x: bigint): bigint {{ return {expression}; }}
             function f_ensures(x: bigint, result: bigint): boolean {{ return result === x; }}"
            ))
        };
        assert_eq!(make(body)?.definitions, make("x")?.definitions);
    }
    let invalid = "function f(x: bigint): string { return x as unknown as string; }
                   function f_ensures(x: bigint, result: string): boolean { return true; }";
    assert!(program::translate(invalid).is_err());
    let nullable = "function f(x: string | undefined): string { return x!; }
                    function f_ensures(x: string | undefined, result: string): boolean { return true; }";
    assert!(program::translate(nullable)?
        .definitions
        .contains("Term.asText"));
    Ok(())
}

#[test]
fn interfaces_preserve_inherited_fields_and_module_coverage() -> Result<()> {
    let valid = include_str!("../../../../proofs/interfaces.ts");
    let checked = program::translate(valid)?;
    assert_eq!(checked.claims.len(), 2);
    for invalid in [
        valid.replace("extends Horizontal, Vertical", "extends Vertical"),
        valid.replace("extends Horizontal, Vertical", "extends Missing"),
        valid.replace("readonly y: bigint", "readonly y?: bigint"),
        valid.replace("readonly y: bigint", "y(): bigint"),
        format!("{valid}\ninterface Horizontal {{ readonly z: bigint }}"),
        format!("{valid}\nfunction unpaired(x: bigint): bigint {{ return x; }}"),
        valid.replace("interface Vertical", "throw 1n; interface Vertical"),
    ] {
        assert!(program::translate(&invalid).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
fn discard_preserves_evaluation_and_rejects_unmodelled_updates() -> Result<()> {
    let code = |body: &str| {
        program::translate(&format!(
            "export function step(x: bigint): bigint {{ {body} }}
         function step_ensures(x: bigint, result: bigint): boolean {{ return result === x; }}"
        ))
    };
    let comma = code("return void (1n / x), x;")?;
    let stmt = code("; debugger; void (1n / x); return x;")?;
    assert_eq!(comma.definitions, stmt.definitions);
    for body in [
        "return ++x, x;",
        "x++; return x;",
        "return +x;",
        "void (x = 1n); return x;",
    ] {
        assert!(code(body).is_err(), "{body}");
    }
    Ok(())
}

#[test]
fn data_type_arguments_are_local_and_preserve_property_names() -> Result<()> {
    let valid = include_str!("../../../../proofs/genericData.ts");
    assert_eq!(program::translate(valid)?.claims.len(), 4);
    let shadow = format!(
        "type T = string; type Keep<T> = ((T));\n{}",
        identity(" ").replace("x: bigint", "x: Keep<bigint>")
    );
    program::translate(&shadow)?;
    for invalid in [
        valid.replace("Pair<T, U>", "Pair<T, T>"),
        valid.replace("Pair<T, U>", "Pair<T, U = boolean>"),
        valid.replace("Pair<T, U>", "Pair<T extends bigint, U>"),
        valid.replace("Pair<bigint, boolean>", "Pair"),
        valid.replace("Pair<bigint, boolean>", "Pair<bigint>"),
        valid.replace("Box<string>", "Box<Box<string>>"),
        valid.replace("Box<string>", "Box<T>"),
        valid.replace("type Box<T>", "type Box<T, U>"),
        valid.replace("type Maybe<T>", "type Box<T>"),
        valid.replace("readonly T: T", "readonly wrong: T"),
        format!("type ReadonlyArray<T> = T;\n{valid}"),
    ] {
        assert!(program::translate(&invalid).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
fn reassignment_changes_only_the_live_slot_after_evaluating_the_rhs() -> Result<()> {
    let valid = include_str!("../../../../proofs/localWrites.ts");
    assert_eq!(program::translate(valid)?.claims.len(), 4);
    let faults = include_str!("../../../../proofs/localWriteFaults.ts");
    assert_eq!(program::translate(faults)?.claims.len(), 3);
    for invalid in [
        valid.replace("let left:", "const left:"),
        valid.replace("let left:", "var left:"),
        valid.replace("left = right;", "x = right;"),
        valid.replace("left = right;", "left = false;"),
        valid.replace("left = right;", "saved = right;"),
        valid.replace("let left:", "left = x; let left:"),
        valid.replace("n *= 3n;", "const n = x; n *= 3n;"),
    ] {
        assert!(program::translate(&invalid).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
fn projection_domains_require_common_keys_and_preserve_key_scope() -> Result<()> {
    for (source, n) in [
        (include_str!("../../../../proofs/indexedTypes.ts"), 5),
        (include_str!("../../../../proofs/mappedTypes.ts"), 4),
        (include_str!("../../../../proofs/recordIndex.ts"), 4),
        (include_str!("../../../../proofs/templateKeys.ts"), 4),
        (include_str!("../../../../proofs/inferElement.ts"), 3),
        (include_str!("../../../../proofs/tupleTypes.ts"), 4),
        (include_str!("../../../../proofs/callableTypes.ts"), 4),
    ] {
        assert_eq!(program::translate(source)?.claims.len(), n);
    }
    let prefix = r#"
        type Either = { kind: "a", value: bigint, a: string } | { kind: "b", value: number };
        type Plain = { key: bigint, active: boolean };
        type Call = (value: bigint) => boolean;
        type Factory = new (value: bigint) => Plain;
    "#;
    for bad in [
        "InstanceType<Call>",
        "ReturnType<Factory>",
        "Parameters<Call>[1]",
        "Parameters<Factory>[0]",
        "ConstructorParameters<Call>[0]",
        "Parameters<Call>[number]",
        "Parameters<typeof unknownFunction>[0]",
        "typeof missing",
        "(this: Plain, x: bigint) => bigint",
        "(x?: bigint) => bigint",
        "(...xs: bigint[]) => bigint",
        "<T>(x: T) => T",
        "{ (x: bigint): string; (x: string): bigint; }",
        "`name${string}`",
        "`name${number}`",
        "Plain extends ReadonlyArray<infer U> ? U : never",
        "Plain extends ReadonlyArray<infer U> ? U : U",
        "Plain extends readonly (infer U)[] ? bigint : boolean",
        "Plain extends readonly (infer U extends string)[] ? U : Plain",
        "[bigint?, string]",
        "[...string[], boolean]",
        "[a?: bigint, b: string]",
        "[...value: string[] | bigint[]]",
        "[a: unknown]",
        "Either[\"a\"]",
        "Either[\"value\" | \"b\"]",
        "Plain[number]",
        "keyof string",
        "Record<string,bigint>",
        "Pick<Plain,\"missing\">",
        "Omit<Plain,keyof Plain>",
        "Readonly<boolean>",
        "{ [K in keyof Plain]?: bigint }",
        "{ [K in keyof Plain as \"alias\"]: bigint }",
        "{ [K in keyof Plain]: Plain[Other] }",
        "{ [Plain in \"key\"]: Plain[Plain] }",
        "{ [K in \"key\"]: K }",
    ] {
        let src = format!("{prefix} type Bad = {bad}; {}", identity(" "));
        assert!(program::translate(&src).is_err(), "{bad}");
    }
    for name in [
        "Readonly",
        "ReadonlyArray",
        "Required",
        "Parameters",
        "ReturnType",
        "InstanceType",
        "ConstructorParameters",
        "Pick",
        "Omit",
        "Record",
    ] {
        let src = format!("type {name}<T> = T; {}", identity(" "));
        assert!(program::translate(&src).is_err(), "{name}");
    }
    Ok(())
}

#[test]
fn update_expressions_require_distinct_initialized_numeric_locals() -> Result<()> {
    assert_eq!(
        program::translate(include_str!("../../../../proofs/stepValues.ts"))?
            .claims
            .len(),
        4
    );
    for body in [
        "const n = x; return n++;",
        "return ++x;",
        "let n = x; const n = n++; return n;",
        "let n = x; const y: number = n++; return n;",
        "let n = true; return n++;",
        "let n = x; const old = n++; return ++old;",
    ] {
        let src = format!(
            "function f(x: bigint): bigint {{ {body} }}
            function f_ensures(x: bigint, y: bigint): boolean {{return y === x;}}"
        );
        assert!(program::translate(&src).is_err(), "{body}");
    }
    Ok(())
}
