# Proving type contracts in TypeScript

[Setup](README.md) · [Execution proofs](Operations.md) · [日本語](Types.ja.md)

Use `--type-level` on one closed TypeScript source at a time. It recognizes files of type alias contracts, annotated generic declarations, overloaded functions, type predicates, assertions, or generic functions with declared return types. The Rust compiler checks each snapshot in strict mode. Lean reads the same source independently and accounts for the claims in declaration order. This mode uses no JavaScript output.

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

[The type model](TypeLevelTypes.lean) uses inclusion of sets of admitted type components in its transitive core. Ordinary conditional tests and type arguments use direct assignment. The final comparison checks both directions. [Evaluation](TypeLevelSemantics.lean) and the [source reader](TypeLevel.lean) connect that relation to the claims. In the [negative example](types/conditionalFault.ts), `Joined<"x" | "y">` yields `2`. The expected union `1 | 2` contains `1`, which cannot be assigned to `2`.

Keep `[]` and `[K]` on the same line as the preceding type. After `type A = [1, 2]`, a new line starting with `[0];` is a separate expression statement. The [source reader](TypeLevel.lean) checks line terminators even in comments so that this cannot silently become an indexed type.

### Infer two parts of a string literal

```ts
type PathParts<T> = T extends `${infer Dir}/${infer Tail}` ? [Dir, Tail] : never;
export type check_path = [PathParts<"a/b/c">, ["a", "b/c"]];
```

The [split examples](types/templateSplit.ts) match the first separator after removing the fixed prefix and suffix. The [proof](TypeLevelSplit.lean) rules out any earlier match, even for overlapping separators. Two occurrences of the same name collect a union of the candidates. With adjacent placeholders the first one consumes one character. For example, `"📦ok"` splits into `"📦"` and `"ok"`. An empty input does not match adjacent placeholders.

The [counterexamples](types/templateSplitFault.ts) include expecting the last slash to split a path and treating the first UTF-16 unit of an emoji as a complete character. The reader declines patterns with a fixed fragment whose edge could split a surrogate pair. Run `node proofs/differential/type-template-boundary.mjs` to reproduce four disagreements between the two compilers on those patterns.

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

The reader accepts flat objects with distinct string keys and scalar values or unions. Index signatures, optional `infer` patterns, ambiguous distributions through aliases and conflicting modifiers on a common key can prevent a verdict. The model assumes the standard ES library without ambient augmentation. For example, `{ id: 1 }` implicitly has `toString`. Comparisons that would need to inspect an inherited member are rejected. The [compiler checks](differential/type-level.mjs) compare the seven implicit keys with `keyof Object` in both compilers.

For the final `check_` or `_ensures` comparison, [these examples](types/optionalAssignment.ts) show when a key may appear on only one side. In a direct assignment, every required property of the target must be present and compatible. Missing optional properties are allowed. A nonempty target whose properties are all optional is a *weak type*. A source with at least one declared property must share a key with a weak target. The extension requires a single flat object on each side and excludes all seven implicit keys.

Direct mutual assignability differs from equality of the sets of types admitted by the model's transitive core. For example, `{ x?: 1 }` and `{ y?: 2 }` each assign both ways with `{}`. [Comparing them directly](types/optionalAssignmentFault.ts) fails because they share no key. Lean proves that both the verdict and the choice of counterexample agree with the core wherever the previous comparison was supported.

[Conditional types and constraints](types/optionalConditions.ts) apply the same direct rule. A bare type parameter distributes over the input union, as do `Extract` and `Exclude`. Each tests the original constituent. For instance, `Extract<{ x?: 1 } | {}, { y?: 2 }>` keeps `{}`, while `Exclude` keeps `{ x?: 1 }`. The results can still assign both ways. The [counterexamples](types/optionalConditionsFault.ts) use `keyof` to make that distinction visible. A tuple wrapper such as `[T] extends [U]` suppresses distribution. The verifier declines a comparison needing the new rule when either side still contains multiple object alternatives.

Passing a check does not add the missing properties to the source. Reading an absent key through a constraint can yield `unknown` in TypeScript, so the verifier declines that read. It also checks each helper's bound after substitution. For example, TypeScript accepts `type R<T extends { y?: 2 }> = T` and `type Bridge<T extends {}> = R<T>`. The verifier declines `Bridge<{ x?: 1 }>` because the actual argument shares no key with the bound on `R`.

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

### Read a function's parameter and return types

```ts
type F = (id: 1, verbose: boolean) => "ok";
export type check_p = [Parameters<F>, [1, boolean]];
export type check_r = [ReturnType<F>, "ok"];
```

For a preceding alias with one closed arrow signature, `Parameters` produces a mutable tuple in declaration order. Labels do not affect assignability. `ReturnType` gives the result type. Each utility can stand alone or take a single indexed access. The [examples](types/functionUtilities.ts) reuse a projected tuple in a generic alias. [Counterexamples](types/functionUtilitiesFault.ts) show how reordering arguments or adding `readonly` changes assignment.

This model assumes the standard library and requires fixed, required parameters with scalar types or unions. It excludes generics on the function, overloads, `this`, optional and rest parameters, and modules that shadow either utility. A parameter that expands to `never` is excluded because `ReturnType` can then produce `any` in strict mode. A return type of `never` is allowed. The proof concerns the declared call signature and makes no claim about a function body.

### Query a literal with `typeof`

```ts
const row = ["x", -3, true, 9n, null] as const;
export type check_slot = [typeof row[1], -3];
export type check_length = [typeof row["length"], 5];
export type check_items = [typeof row[number], "x" | -3 | true | 9n | null];
```

The [query model](TypeLevelQuery.lean) preserves literal types for earlier top-level declarations of the form `const x = literal as const;`. A dense array of literals produces a fixed-length readonly tuple. [Examples](types/typeQuery.ts) show that a type alias or type parameter named `x` leaves the value referenced by `typeof x` in scope. The [counterexamples](types/typeQueryFault.ts) cover widening and assignment to a mutable tuple.

The initializer must be a string, boolean, safe decimal integer, BigInt or a single flat tuple. Tuple elements may also be `null`. The reader rejects holes, spreads, computed initializers, forward references and qualified queries. The claim concerns the inferred type. Runtime freezing and the behavior of JavaScript emitted for the declaration are outside its scope.

### Change the case of string literal types

```ts
type Events<T> = { [K in keyof T as `on${Capitalize<K & string>}`]: T[K] };
type Fields = { id: 1; title?: "Hello" };
export type check_keys = [keyof Events<Fields>, "onId" | "onTitle"];
export type check_title = [Events<Fields>["onTitle"], "Hello" | undefined];
export type check_expand = [Uppercase<"straße">, "STRASSE"];
```

The [examples](types/stringMapping.ts) apply `Uppercase`, `Lowercase`, `Capitalize` and `Uncapitalize` to finite unions of string literals and to `never`. The first character alone can expand, as in `Capitalize<"ßeta">` giving `"SSeta"`. If `Lowercase` maps both `id` and `ID` to the same key, the values form a union. See the [counterexamples](types/stringMappingFault.ts) and [local overrides](types/stringMappingShadow.ts).

The [mapping table and proofs](TypeLevelString.lean) cover ASCII, Latin-1 and selected additional characters, including kana, CJK ideographs and some emoji. The two first-letter operations preserve the UTF-16 suffix exactly. A broad `string` or a union with an unsupported character at any converted position leads to an inconclusive verdict. Full Unicode case mapping remains open.

For `Capitalize<"𐐨xx">` the local Rust compiler produces `"𐐨xx"` and TypeScript 7 produces `"𐐀xx"`. The former converts one UTF-16 code unit and the latter a complete Unicode scalar. The verifier declines either claim about this input. Run `node proofs/differential/type-case-boundary.mjs` to reproduce the difference.

### Map arrays and fixed tuples

The [array and tuple examples](types/sequenceUtilities.ts) cover `Readonly`, `Required`, `Partial` and direct copies over a type parameter. The reader accepts `ReadonlyArray<T>` and `readonly T[]`. With strict null checks and the default optional-property setting, `Required` removes `undefined` from an array index. A fixed tuple position is already required, so an explicit `undefined` remains in its value type.

```ts
type Mutable<T> = { -readonly [P in keyof T]: T[P] };
export type check_array = [Required<ReadonlyArray<1 | undefined>>, readonly 1[]];
export type check_tuple = [Required<readonly [1 | undefined]>, readonly [1 | undefined]];
export type check_flip = [Mutable<readonly [false, 2]>, [false, 2]];
```

`Partial` adds `undefined` to array elements. The [counterexamples](types/sequenceUtilitiesFault.ts) include `Partial<never[]>`, whose element type is `undefined`. For `Partial<unknown[]>`, the element type stays `unknown`. A nonempty tuple would gain optional positions, so the reader rejects that application. Closed arguments are still required for `Required` and `-?`.

Direct copies operate separately on each union branch. For arrays and tuples, only the value expression `T[P]` with `P in keyof T` is supported. A remapping such as `as P` can change which methods exist after `-readonly`, so these sequence remappings are rejected. [Local aliases](types/sequenceUtilitiesShadow.ts) can replace the three utility names. The reader reserves `Array` and `ReadonlyArray`.

### Read sequence types by index

```ts
type Row = readonly ["start", 42 | undefined, true];
export type check_slot = [Row[1], 42 | undefined];
export type check_length = [Row["length"], 3];
export type check_implicit = [Row[never], Row[number]];
```

The [index examples](types/sequenceIndex.ts) check `Row[K]` on all eight subsets of `0 | 1 | 2`. In particular, when `K = never`, the tuple's numeric index signature yields the union of its element types. A record with only named properties gives `never` for `{ x: 1 }[never]`. In the [counterexamples](types/sequenceIndexFault.ts), expecting the same answer for a tuple misses `"left"`.

The [index rules](TypeLevelIndex.lean) accept `number`, nonnegative safe integers, decimal strings in canonical form, `"length"` and unions of those keys. A specific tuple index must name an existing position. An array's length has type `number`. Even a string literal has length type `number` and element type `string`. For runtime bounds and side effects, see [`--pure-text`](Operations.md).

## Check both branches of a type guard

```sh
target/debug/ts-verify --type-level proofs/guards/typeGuards.ts
target/debug/ts-verify --type-guards proofs/guards/typeGuardsFault.ts
```

For an exported unary `function isA(x: T): x is A`, a result of `true` requires
membership in A and `false` requires nonmembership. Both statements apply to
every modeled input of T. The [classification proof](TypeGuards.lean) preserves
the observations in the restricted expression language across 16 classes.
The [reader](TypeGuardsRead.lean) checks all declarations, parameter bindings,
targets, short-circuit values and Boolean returns. It supports primitive tests,
references, unions and intersections, branches, `Object.is`, `Number.isNaN`
and `Number.isFinite` with the original intrinsics.

For example, [testing only positive zero](guards/typeGuardsFault.ts) with
`Object.is(x, 0)` misses `-0`, a member of the TypeScript literal type `0`.
A guard based on `!!x` misses the empty string. The examples also exercise
`NaN`, infinity, null and callable objects. The proof covers the modeled
input domain. This reader excludes arbitrary user calls, accessors, structural
object types and comments.

## Check assertions on normal return

```sh
target/debug/ts-verify --asserts-type proofs/objects/assertTruthyFault.ts
target/debug/ts-verify --batch --type-level --jobs 1 --json proofs/objects/assertNeverInput.ts proofs/objects/assertAlwaysThrows.ts
```

An assertion promises its condition when it returns normally. A private guard
before it is checked on both branches even if the assertion happens to be
correct. [The proofs](AssertionsType.lean) also determine whether a declaration
admits any inputs and whether it can return normally. An empty domain and an
assertion that throws on every input both satisfy a normal-return implication
vacuously. The results distinguish them.

| Declaration | Admits an input | Can return normally |
| --- | --- | --- |
| [assertUnreachable](objects/assertNeverInput.ts) | No | No |
| [isImpossible](objects/assertAlwaysThrows.ts) | Yes | Yes, returning false |
| [assertImpossible](objects/assertAlwaysThrows.ts) | Yes | No |

The batch and harness fields `predicate_inputs` and `normal_returns` follow
declaration order. The latter is recorded for assertion files and their helpers.
Use `--asserts` to check emitted JS too. A proof in `--type-level` or
`--asserts-type` only uses the original TS source.

## Check overloads and the implementation

```sh
target/debug/ts-verify --type-level proofs/overloads/route.ts
target/debug/ts-verify --overload-type proofs/overloads/shadow.ts
```

The [source checker](OverloadType.lean) requires a nonempty modeled input domain for each unary signature. It checks the implementation on its whole domain, including inputs outside the public overloads. If multiple overloads accept an input, every applicable postcondition must hold. The assertion that a signature holds covers all its modeled inputs, independent of which overload a caller resolves first.

In [shadow.ts](overloads/shadow.ts) the first overload accepts `unknown`. The third promises `bigint` but returns the number `0` for `0`. The fourth promises `string` for an object but returns an input function unchanged. Both are reported. The domain treats objects and functions as references. See [boundary tests](OverloadTypeTests.lean) for `NaN`, signed zero and arbitrary function identities. Use `--overload` to check emitted JS as well.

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

### Calls through primitive wrapper types

The [modeled domain](Assertions.lean) of `object` contains object and function references. A TypeScript caller can pass a value outside that domain through a wrapper type.

```ts
function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}
const expected = { ok: true };
const actual: typeof expected = both<Number, typeof expected>(-0, expected);
```

Both type checkers accept this call without a cast. At runtime `actual` is `-0` and `actual.ok` is `undefined`. The [boundary proof](GenericPairBoundary.lean) shows that `both` returns its second argument on every admitted input. With `-0`, the empty string or `false` in the first position, the call falls outside the domain and returns the first argument. Run `node proofs/differential/generic-boxed.mjs` to type-check and execute the [client](generics/boxedClient.ts). These three observations contribute no successful proofs.

### Checking whether a function has any inputs

All five return contracts in the [input example](generics/emptyDomain.ts) hold. Three hold vacuously because their functions admit no inputs. For example, `impossible<T extends never>(x: T): T` passes even though it returns `1n`. Under the same bound, `optional` accepts `undefined` because its argument type is `T | undefined`.

```sh
target/debug/ts-verify --type-level proofs/generics/emptyDomain.ts
target/debug/ts-verify --batch --type-level --json proofs/generics/emptyDomain.ts proofs/generics/emptyForward.ts
```

The message `proved vacuously` means the checker has also proved there are no admissible inputs. The contract still holds, so the exit code is 0. For those five functions the per-file `generic_inputs` in batch mode is `[false, false, true, false, true]` in source order. A CI job that requires an input for every generic function can additionally check `empty_generic_domains == 0`.

The [proof](GenericFunction.lean) equates the computed Boolean to the existence of a permitted combination of type arguments and values. Type parameters occur only positively in argument types, so enlarging a refinement to its upper bound preserves any admissible input. At that bound only the value tags matter. Each certificate states `HasInput` or its negation for each function. An input for one instantiation does not imply an input for every instantiation.

## Scope

These proofs establish statements under the Lean definitions. Agreement with all TypeScript rules, the full Rust compiler and JavaScript engines remains unproved. The [differential tests](differential/README.md) ask both compilers to check independently generated assertions. Those tests help expose discrepancies and contribute no axioms to the certificates.
