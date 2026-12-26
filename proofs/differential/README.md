# Optional JavaScript differential check

From the repository root, build the compiler and verifier and run the registered differential suites.

```sh
cargo build --locked --release -j 2 -p tsc-rs-cli -p tsc-rs-verify
export RUST_TEST_THREADS=1 LEAN_NUM_THREADS=1
target/release/ts-verify --harness --node --json > target/node-comparison.json
target/release/ts-verify --harness --node --strict --json > target/node-strict.json
target/release/ts-verify --harness --node --case for-await --case spread-order --case async-array-find --case regexp-boundary --json
```

The catalog covers primitive calculations, UTF-16 strings, optional chains, templates, lexical boundaries, loops, properties, classes, proxies, promises, iterators and generators. Each suite uses fixed inputs or a fixed generator. Run only in a trusted checkout. Regular verification and `--batch` never send a submitted program to Node.

The [KPI report](../harness/README.ja.md) separates exact model comparisons (`node_matches`), known differences (`node_differences`), syntax rejected by both sides (`node_syntax_rejections`) and unsupported inputs (`node_unsupported`). Some suites compare contract judgments or event traces. These finite observations do not add to proved contracts. All suites reject unexpected observations. In addition, `--strict` returns nonzero for any remaining known difference. See [async iterator cleanup](for-await.md), [spread getter order](spread-order.md), [early exit in a search](async-array-find.md) and [Unicode word boundaries](regexp-boundary.md) for reproductions.

## Type contracts and erased generics

```sh
target/release/ts-verify --harness --node --jobs 1 --case type-level --case variance --case generic-functions --case generic-pairs --json
target/release/ts-verify --harness --node --jobs 1 --case generic-modules --case generic-calls --json
target/release/ts-verify --harness --node --jobs 1 --case pure-text --case pure-index --json
target/release/ts-verify --harness --node --jobs 1 --case import-types --case namespace-project --json
```

[Type guards](type-guards.mjs) checks both truth values against the declared type on 32 inputs per function. The 147 predicates cover numeric edge cases, objects, functions and primitive values. The source-only proof itself needs no JS execution.

[Alias contracts](type-level.mjs) instantiate every finite domain and check inferred results, expected types and both assignment directions. The cases include `typeof` queries on [literal constants and readonly tuples](../types/typeQuery.ts), array and tuple copies, known element positions, numeric index signatures and the empty union as an index. [Variance](variance.mjs) compares annotation diagnostics with structural assignments between concrete instances. The harness requires both tsc-rs and TypeScript 7 for these two suites. Set `TS_VERIFY_REFERENCE_TSC` to override the reference executable. [Unary generic functions](generic-functions.mjs) and [two-parameter functions](generic-pairs.mjs) compare the values returned by the emitted program with the model. [Mixed signatures](generic-modules.mjs) and [forwarding calls](generic-calls.mjs) exercise declaration order, argument handling and counterexamples. These measurements complement the [proofs](../Types.md).

[Template matching](type-template-boundary.mjs) checks four literal patterns using a high or low surrogate next to an inferred variable. In these cases `tsc-rs` splits the pair in `📦` and TypeScript 7 preserves it. The alias suite checks that Lean declines these patterns. It also checks adjacent inferred variables, repeated names and overlapping separators within the supported fragment.

The string mapping matrix checks every Latin-1 input unit under four operations. The [standalone case boundary](type-case-boundary.mjs) records a difference over the first UTF-16 surrogate pair of a Deseret letter. Lean rejects that mapping and this input adds no successful match.

Run `node proofs/differential/generic-boxed.mjs` separately to see how TypeScript admits a falsy primitive through a wrapper type. Both compilers check and emit the [client](../generics/boxedClient.ts). The script observes three calls outside the [proved object domain](../GenericPairBoundary.lean) and one call with a real object. These observations stay outside the proof and match totals.

[Pure text](pure-text.mjs) checks UTF-16 lengths and short-circuiting on primitive strings. [Index reads](pure-index.mjs) installs getters on `String.prototype` in the test process to observe inherited property reads and exceptions. The [type contract suite](type-level.mjs) includes indexed access, key remapping, utility types, shadowing and conditional inference from record fields.

[Type imports](import-types.mjs) checks that a declaration file used through `import(…)` leaves no runtime dependency. [Namespace projects](namespace-project.mjs) compares calls through several export paths and checks the identity of shared module objects.

## Checking effects and completion order

Run a subset with `--harness --node --case receivers --case factory --case blocks --case resources`. [receivers](receivers.mjs) checks proxy receiver identity, private getters and prototype traps. [factory](factory.mjs) observes object histories. [blocks](blocks.mjs) checks which completion survives cleanup. [resources](resources.mjs) records disposal, nested errors, and promise turns using a runtime that supports explicit resource management. The array suites include [changes during iteration](array-foreach.mjs), [stable sorting](array-sort.mjs) and [stack operations](array-stack.mjs). Each runner reports its finite test count separately from the corresponding universal proofs.

[graphs](graphs.mjs) checks object and array identity, initial and final heaps, detached references, descriptors, key order and return values. [async-iteration](async-iteration.mjs) covers early exits from a single iterator pull. [async-using](async-using.mjs) adds disposal before close, the pending state between jobs and suppressed errors. Run these with `--harness --node --case graphs --case async-iteration --case async-using`.

[promise-deferred](promise-deferred.mjs) compares reaction order and settlement with two promise capabilities. [async-array-find](async-array-find.mjs) checks early exit and iterator cleanup. [async-array-fold](async-array-fold.mjs) checks the return value, predicate and timing of iterator steps and fulfillment with both plain arrays and instrumented iterators. [disposable-stacks](disposable-stacks.mjs) exercises synchronous and asynchronous disposal, transfer and errors.

[array-decisions](array-decisions.mjs) replays callback witnesses and checks additional arrays. [regexp](regexp.mjs) compares Boolean results and shortest counterexamples using UTF-16 code units, including lone surrogates. [regexp-index](regexp-index.mjs) checks repeated calls with a shared `lastIndex`. [regexp-boundary](regexp-boundary.mjs) isolates matches at a surrogate boundary. These runtime observations supplement the Lean proofs.

[with](with.mjs) compares generated classic scripts with own, inherited and absent properties and `Symbol.unscopables` masks. [jsx](jsx.mjs) and [jsx-contracts](jsx-contracts.mjs) also exercise the weighted child reducer.

[umd](umd.mjs) loads the same script with controlled CommonJS, AMD and global bindings, including cases where both loaders are present. [jsx-contracts](jsx-contracts.mjs) compares individual component results and the renderer, including an unused component.

[commonjs-project](commonjs-project.mjs) compares the direct interpreter, linked calls, symbolic evaluation and Node across two projects. [overloads](overloads.mjs) exercises overlapping signatures, implementation results and counterexamples. [commonjs](commonjs.mjs) checks exported invocation paths and rejects attempts to call private members. [namespace](namespace.mjs) exercises nested calls, reopened declarations, merged classes and counterexample replays. [assertions](assertions.mjs) checks normal and exceptional completion, including the private predicate and the public assertion separately. [jsx](jsx.mjs) compares the order of attribute and child evaluation and the resulting factory calls. [raw-template](raw-template.mjs) compares UTF-16 output, including backslashes, normalized line endings and lone surrogates. [enums](enums.mjs) checks numeric reverse mappings and string members. [const-enums](const-enums.mjs) checks inlined constants in emitted branches. [fluent](fluent.mjs) follows mutations through a chain of methods returning the receiver. [regexp-position](regexp-position.mjs) compares first-match offsets and equality of offsets from two searches. [async-generator-queue](async-generator-queue.mjs) submits requests without waiting for earlier ones to finish.

## Primitive expression suite

For the standalone primitive suite, run `node proofs/differential/check.mjs` with Node.js and the Lean toolchain pinned in [lean-toolchain](../lean-toolchain). It takes no arguments and needs no package installation beyond those tools.

The script compiles the required Lean modules from this checkout into a temporary directory. Node executes only fixed, locally generated test functions in strict mode. [Execute.lean](Execute.lean) reads those same functions as data, then compares the small-step interpreter at its computed cost bound with the compositional evaluator. A different value, exception, rejected program or exhausted bound fails the check. Known unsupported coercions, such as mixed BigInt and Number comparisons, are counted separately. Numeric results distinguish signed zeros and preserve binary64 bits except for NaN payloads. String results preserve UTF-16 code units.

The 20,566 distinct cases cover arithmetic, precedence, short-circuiting, lexical scope and evaluation order when two subexpressions throw different errors. The test is finite and does not prove engine conformance. Node.js and this script are outside the proof checker.

[ESMeta's interpreter](https://github.com/es-meta/esmeta/blob/8a9c0f22685fc6a9e121946c0d95a1b5486da2f2/src/main/scala/esmeta/interpreter/Interpreter.scala#L588-L698) is a useful reference for separating specification operations from language operators. Its [IR modulo](https://github.com/es-meta/esmeta/blob/8a9c0f22685fc6a9e121946c0d95a1b5486da2f2/src/main/scala/esmeta/interpreter/package.scala#L13-L19) differs from JavaScript [BigInt remainder](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-bigint-remainder) for inputs such as `-7n % 3n`. The latter returns `-1n`. [EvaluateCall](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-evaluatecall) specifies when argument evaluation can throw. No ESMeta installation is needed.
