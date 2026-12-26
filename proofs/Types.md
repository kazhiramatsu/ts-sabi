# Proving type contracts in TypeScript

[Setup](README.md) · [Execution proofs](Operations.md) · [日本語](Types.ja.md)

Use `--type-level` on one closed TypeScript source at a time. It recognizes files of type alias contracts, annotated generic declarations, or generic functions with declared return types. The Rust compiler checks each snapshot in strict mode. Lean reads the same source independently and accounts for the claims in declaration order. This mode uses no JavaScript output.

```sh
cargo build --locked --release -p tsc-rs-cli
cargo build --locked -p tsc-rs-verify
v=target/debug/ts-verify
"$v" --type-level proofs/types/conditional.ts --emit target/Types.lean
"$v" --type-level proofs/types/conditional.ts --replay target/Types.lean
"$v" --type-level proofs/variance/methods.ts
"$v" --type-level proofs/generics/returnType.ts
"$v" --batch --type-level --jobs 1 --json proofs/types/template.ts proofs/types/tupleInference.ts
```

Exit 0 requires every claim to hold. Exit 1 reports a Lean-checked counterexample. Exit 2 means the verifier could not decide the file. The standalone certificate contains the source. Even a whitespace edit invalidates a previous certificate on replay.

## Specify the result of a type alias

```ts
type Item<T> = T extends readonly (infer E)[] ? E : never;
export type check_values = [Item<readonly [1, "x"]>, 1 | "x"];

type DropNull<T> = T extends null ? never : T;
export type DropNull_ensures<T extends 1 | 2 | null> =
    T extends number ? T : never;
```

Each `check_name = [Actual, Expected]` requires assignability in both directions. This can hold for different spellings and does not imply substitutability in every type expression. A `Name_ensures` specification compares an earlier alias `Name` with its expected result at the same type arguments. Other aliases are helpers. Empty inventories are rejected.

For `DropNull`, the checker covers all eight subsets of the bound, including `never` and the entire union. Multiple parameters use a Cartesian product. The combined domain is limited to ten literal alternatives. An unsupported substitution prevents a complete verdict. The certificate contains `type_level_coverage` for the declaration list and substitution counts and `type_level_program` for the result.

[Examples](types/conditional.ts) cover [conditional types](https://www.typescriptlang.org/docs/handbook/2/conditional-types.html), distribution, suppression with `[T]`, arrays and `infer`. [Tuple inference](types/tupleInference.ts) includes prefix, suffix, rest, multiple candidates and mutability. [Templates](types/template.ts) cover finite products and matching UTF-16 strings. Expansion is limited to 128 combinations and 4096 code units per string. Numeric literals are safe integers. The reader rejects `any`, dependent bounds and unbounded enumeration, among other unsupported forms.

[Assignability](TypeLevelTypes.lean) is defined by inclusion of the sets of admitted type components. [Evaluation](TypeLevelSemantics.lean) and the [source reader](TypeLevel.lean) connect that relation to the claims. In the [negative example](types/conditionalFault.ts), `Joined<"x" | "y">` yields `2`. The expected union `1 | 2` contains `1`, which cannot be assigned to `2`.

## Verify variance annotations

Use `--variance` to select this check explicitly. For interfaces and type aliases with [variance annotations](https://www.typescriptlang.org/docs/handbook/2/generics.html#variance-annotations), the model follows parameter occurrences through function arguments, results and fields. It proves structural assignability between two instances for all substitutions respecting the declared directions. Unannotated parameters stay fixed. This permits a stricter annotation than the inferred variance.

Compare the [method examples](variance/methods.ts) with the [function properties](variance/methodsBroken.ts). Negative results use `string` and `string | number` in opposite directions. Compiler diagnostic TS2636 is accepted only when the set of rejected declaration names agrees with the [independent Lean refutations](VarianceProgram.lean). Other compiler errors prevent a verdict.

## Check erased assertions

```ts
export function changed<T extends bigint>(x: T): T {
    return 1n as T;
}
```

[Type assertions](https://www.typescriptlang.org/docs/handbook/2/everyday-types.html#type-assertions) disappear at runtime. This function passes the compiler and fails the contract at `T = 0n` and `x = 0n`. It returns `1n`.

```sh
"$v" --generic-type proofs/generics/falseType.ts
"$v" --generic proofs/generics/generic.ts --emit-js target/Generic.mjs --emit target/Generic.lean
"$v" --generic proofs/generics/genericFault.ts
```

The first and third commands intentionally exit 1. The source-only mode `--generic-type` verifies the declared return type. Use `--generic` to also check the emitted JavaScript. Each supported function has one type parameter and one value argument. The type parameter ranges over arbitrary subsets of its upper bound. The [proof](GenericFunction.lean) uses positive occurrences in unions and intersections to show that any violation already occurs at the empty set or a singleton containing the input. Some semantic singletons have no literal type syntax in TypeScript.

For primitive arguments, the [execution theorem](GenericFunctionMachine.lean) also establishes the named export's result, unchanged external state and an empty access trace. The generic model treats object and callable references as opaque identities. These inputs have no scalar machine replay. Property access and calls on the argument are excluded. For value postconditions on ordinary functions, see [pure contracts](README.md#start-with-pure-functions).

## Scope

These proofs establish statements under the Lean definitions. Agreement with all TypeScript rules, the full Rust compiler and JavaScript engines remains unproved. The [differential tests](differential/README.md) ask both compilers to check independently generated assertions. Those tests help expose discrepancies and contribute no axioms to the certificates.
