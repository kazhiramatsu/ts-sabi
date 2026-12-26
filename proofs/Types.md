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

### Read properties and transform object types

```ts
type Choice = { kind: "left"; value: 1 } | { kind: "right"; message: string };
type Copy<T> = { readonly [P in keyof T]: T[P] };
type Common = { [P in keyof Choice]: Choice[P] };
type Value<T> = T extends { value: infer V } ? V : never;

export type check_keys = [keyof Choice, "kind"];
export type check_tags = [Choice["kind"], "left" | "right"];
export type check_each = [Value<Copy<Choice>>, 1];
export type check_once = [Value<Common>, never];
```

`keyof Choice` contains only the key shared by both branches. `Choice["kind"]` gathers the possible values from both. In [the record example](types/records.ts), `Profile[K]` is checked for all 16 subsets of four keys. Its [negative cases](types/recordsFault.ts) include a key that exists only on one branch.

`Copy<T>` maps each branch of the type parameter separately. This preserves the left branch's `value`, so `check_each` finds `1`. The concrete mapping `Common` creates a single object with just `kind`. The conditional in `check_once` consequently yields `never`. The [mapped examples](types/mapped.ts) also exercise `+readonly`, `-readonly`, `+?` and `-?`. Object property `readonly` does not affect this assignability test. With strict null checks and `exactOptionalPropertyTypes` disabled, reading an optional field includes `undefined`. Removing `?` strips `undefined` from a previously optional field. A [counterexample](types/mappedFault.ts) distinguishes an optional property from a required property whose value can be `undefined`.

[Object inference](types/objectInference.ts) supports required fields, literal tags and repeated `infer` names. The latter collect a union of candidates. Writing `[T] extends [{ value: infer V }]` tests the whole union. One missing or optional `value` makes that test fail, as shown by the [inference counterexamples](types/objectInferenceFault.ts).

[Key remapping](types/remap.ts) uses `as` to rename, duplicate or drop keys. Mapping every key to `never` gives `{}`. When `a` and `b` both map to `all`, the value expression runs once with `K` equal to `"a" | "b"`. In the [collision example](types/remapFault.ts), `[K] extends ["a"] ? true : false` therefore gives `false`. The reader accepts finite string keys and up to 512 source–destination pairs per object. It rejects collisions whose source properties disagree on `readonly` or optionality. Comparisons involving `{}` and non-object types may also require rules outside the model.

The reader accepts flat objects with distinct string keys and scalar values or unions. Index signatures, optional `infer` patterns and ambiguous distributions through aliases are outside this fragment. A missing optional property or conflicting modifiers on a common key can also prevent a verdict. The model assumes the standard ES library without ambient augmentation. For example, `{ id: 1 }` implicitly has `toString`. Comparisons that would need to inspect an inherited member are rejected. The [compiler checks](differential/type-level.mjs) compare the seven implicit keys with `keyof Object` in both compilers.

### Use standard utility types

[Utility types](types/utilities.ts) let you state a law over all subsets of a key set. For example, `Select_ensures` checks that picking keys gives the same result as omitting their complement, including when `K` is `never`.

```ts
type Profile = { readonly id: 1; tag?: "ok" | undefined; active: boolean | undefined };
type Select<K extends keyof Profile> = Pick<Profile, K>;
export type Select_ensures<K extends keyof Profile> = Omit<Profile, Exclude<keyof Profile, K>>;
```

`Partial`, `Required` and `Readonly` act on each object branch. `Pick` and `Omit` build a single object from common keys. This distinction can change a later conditional, as the [negative examples](types/utilitiesFault.ts) show. `Record` takes finite string keys and scalar values. `Extract` and `Exclude` test each union alternative. `NonNullable` removes `null` and `undefined` and maps `unknown` to `{}`.

Removing optionality can depend on when a type is instantiated. In `type G<T> = Required<{ x?: T }>["x"]`, the projection is evaluated before substitution, so `G<undefined>` is `undefined`. In `Required<{ x?: undefined }>["x"]`, the result is `never`. The reader therefore requires closed arguments for the standard `Required` and for aliases using `-?`. Direct generic copies such as `type R<T> = { [P in keyof T]-?: T[P] }` can still be declared. A bound key can index a closed result such as `R<Profile>[K]`.

The [model](TypeLevel.lean) assumes the standard TypeScript 7.1 definitions of these nine aliases. A [local declaration](types/utilitiesShadow.ts) takes precedence throughout the module. Forward references are rejected. The proof concerns the modeled definitions. The [differential suite](differential/type-level.mjs) checks a finite collection of calls against each compiler's library.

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
"$v" --type-level proofs/generics/pairType.ts
"$v" --generic proofs/generics/choose.ts
"$v" --type-level proofs/generics/mixed.ts
"$v" --generic proofs/generics/calls.ts
"$v" --type-level proofs/generics/callsFault.ts
```

The first, third and final commands find counterexamples and exit with code 1. The source-only mode `--generic-type` verifies the declared return type. Use `--generic` to also check the emitted JavaScript. A [single module](generics/mixed.ts) can contain functions with one type parameter and one value argument alongside functions with two of each. The type parameter ranges over arbitrary subsets of its upper bound. The [proof](GenericFunction.lean) uses positive occurrences in unions and intersections to show that any violation already occurs at the empty set or a singleton containing the input. Some semantic singletons have no literal type syntax in TypeScript.

For example, [signedZero.ts](generics/signedZero.ts) returns positive zero when `stabilize` receives `-0`. TypeScript treats the two literal types as mutually assignable. The Lean model distinguishes the signs just as `Object.is` does. Choosing the set containing only `-0` refutes the modeled contracts of `stabilize` and `forwarded`. The result of `widened` still satisfies its `number` contract.

The [two-argument proof](GenericPair.lean) checks [coalesce](generics/choose.ts) against `T | U`. In [swapped](generics/chooseFault.ts) the instantiation `T = "a"`, `U = "b"` permits returning `"b"` at runtime even though the return declaration requires `T`. Use `--generic-pair-type` or [`--generic-pair`](GenericPairMachine.lean) to require two arguments explicitly.

[Unary functions](generics/calls.ts) can forward their argument unchanged with `return wrap(x)`. This requires an acyclic call graph and one argument per function throughout the file. In [callsFault.ts](generics/callsFault.ts), `through(0n)` reaches `forged` via `wrap` and returns `1n`. This violates all three contracts for the singleton type `0n`. The same result satisfies the broader return type `bigint` in `broad`. Counterexamples include a [source call path](GenericCallTrace.lean). For primitive inputs, the JavaScript check also certifies the [execution path](GenericCallTraceMachine.lean).

For primitive arguments, the [execution theorem](GenericFunctionMachine.lean) also establishes the named export's result, unchanged external state and an empty access trace. The generic model treats object and callable references as opaque identities. These inputs have no scalar machine replay. Property access and calls on the argument are excluded. For value postconditions on ordinary functions, see [pure contracts](README.md#start-with-pure-functions).

## Scope

These proofs establish statements under the Lean definitions. Agreement with all TypeScript rules, the full Rust compiler and JavaScript engines remains unproved. The [differential tests](differential/README.md) ask both compilers to check independently generated assertions. Those tests help expose discrepancies and contribute no axioms to the certificates.
