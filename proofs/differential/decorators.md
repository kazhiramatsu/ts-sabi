# Non-legacy class decorators

The Lean reader checks TypeScript and its ESNext output independently.
Both must describe the same local class, named decorators, use site and
bigint postcondition. Decorator expressions are direct local references.
All bodies are closed over the input and a local log. No decorator can
retain a context, inspect metadata or observe function identity. A public
instance method and a public auto-accessor have their own wrappers.
The generic core also models class replacement and invalid replies.

The interpretation follows the order used by TypeScript's
[`__esDecorate` and `__runInitializers`](https://github.com/microsoft/tslib/blob/main/tslib.es6.mjs).
The [proposal overview](https://github.com/tc39/proposal-decorators#adding-initialization-logic-with-addinitializer)
describes when extra initializers run. The [May 2026 TC39 meeting](https://github.com/tc39/notes/blob/main/meetings/2026-05/may-19.md#decorators-for-stage-27)
moved decorators back to Stage 2.7. This check makes no claim about a
final ECMAScript edition or legacy experimental decorators.

## Run the comparison

Build the release compiler, then run the check from the repository root.

```sh
node proofs/differential/decorators.mjs
node proofs/differential/decorators.mjs --deno
```

The default run compiles 16 fixed modules in strict mode, once for ESNext
and again for ES2022. Lean reads the original TS and the ESNext text.
Node v25.2.1 cannot parse decorator syntax directly, so Node runs the
ES2022 output. This independent check exercises the emitter's helper
transform, which is outside the source-pair theorem. The runner compares
the original module against a second instrumented copy and checks both
against Lean for eight inputs per module. A compiled Lean build can be
selected with `LEAN_PATH`. Otherwise a private build is created.

The trace records decorator application (D), extra initialization (E),
auto-accessor initialization (I), reads (G), method adjustments (M) and
writes (S). Numbers in parentheses are the inputs to each transformation.
Receiver identity and prototype descriptors are also checked. The two
named examples have these predicted results for every bigint input.

| Fixture | Result | Initializer log |
| --- | --- | --- |
| `basic.ts` | `2 * x + 135` | `123` |
| `stacked.ts` | `6 * x + 415342` | `415263` |

## Optional Deno comparison

The second command also gives Deno the ESNext output with a `.ts`
extension to request its separate source transform. No packages or
external scripts are downloaded. Its final line is a JSON report with
counts, every differing fixture index and input, expected and actual
values, and any unrecognized traces. The command fails for unrecognized
differences. Exact matches are always accepted.

Deno 2.6.3 on macOS arm64 ran accessor extra initializers before the
backing slot's initial value in all 128 observations. In the eight runs
of `stacked.ts` it additionally reversed the two returned `init`
functions. For input `5n`, TypeScript ran the outer doubling operation
followed by the inner addition of five. Deno first added five, then
doubled. After the setter multiplied by three, the results were
`415372n` and `415387n`, respectively.

Only these two alternate orderings and their combination are recognized.
`DecoratorCases.lean` recomputes all intermediate arguments, postcondition
values and traces for each alternate order. They are used exclusively
for the optional diagnostic. The proof and the default Node comparison
always require the original order.
