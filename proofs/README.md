# Verifying a TypeScript file with Lean

[日本語の手引き](README.ja.md) · [JavaScript execution, effects and asynchronous code](Operations.md) · [Harness and KPIs](harness/README.ja.md) · [Optional javascript-lean integration](interop/README.md)

`ts-verify` verifies every implementation in a closed, pure TypeScript file or a
project of local modules against explicit contracts. The verifier uses Rust and Lean 4. It runs
separately from the compiler and needs no Python, Node.js or Mathlib. Install
Lean through elan using the [local pin](lean-toolchain). From this checkout
with the default Cargo target directory, run

```sh
cargo build --locked --release -p tsc-rs-cli
cargo build --locked -p tsc-rs-verify
target/debug/ts-verify proofs/program.ts --emit target/program.lean
target/debug/ts-verify proofs/program.ts --replay target/program.lean
target/debug/ts-verify --require-source proofs/direct.ts --emit target/direct.lean
target/debug/ts-verify --require-source proofs/direct.ts --replay target/direct.lean
target/debug/ts-verify proofs/flow.ts
target/debug/ts-verify proofs/concat.ts
target/debug/ts-verify proofs/broken.ts
```

The last command intentionally exits with status 1. It finds an increment
bug at `9007199254740993n`, a missing `NaN` case, and a division by zero.

| Exit | Meaning |
| --- | --- |
| 0 | Lean proved `FileCorrect` for all declared inputs of every implementation and any extra goal requested. |
| 1 | Lean refuted the requested goal with at least one witness. Other functions may remain undecided. |
| 2 | No verdict. Examples include missing specifications, unsupported syntax, type errors, inconclusive automation and stale certificates. |

On a refuted file the verifier still attempts to prove every other
implementation. It reports one of `proved`, `counterexample` and `unknown`
for each task. In [broken.ts](broken.ts) the helper `successor` is proved
and three other functions are refuted. [Assessment.lean](Assessment.lean)
ties the findings to the source declarations. `finding_for_declaration`
gives each declaration its unique finding, including the associated
specification. When all tasks are decided, `source_decided` proves that
the whole-file law holds exactly when every entry is proved. An unknown
entry alone cannot produce a certificate or a status of 1.

When Lean fails on a generated obligation, the verifier identifies the
implementation and its contract by their source names and one-based
line and UTF-16 column numbers. A failed tactic leaves the claim open.

Accept only status 0 in a build. `--emit` writes a new standalone certificate
for either verdict. The certificate embeds every Unicode scalar of the
UTF-8 input, including comments and line endings, in `sourceText`. Treat it
as sensitive as the source. To check
that a certificate matches the current file use `--replay` in the same mode. It regenerates
and checks the proof from the current source, then compares the bytes.
It never executes a supplied certificate. A trusted, locally generated file
can also be checked independently with
`(cd proofs && lean -j1 -DwarningAsError=true ../target/program.lean)`.

Each Lean invocation uses `-j1`. The default harness and batch commands use
one worker. Run Rust tests with `RUST_TEST_THREADS=1` to keep separate tests
from starting several checks at once.

## Start with type contracts

[Type contracts](Types.md) describe mutual assignability, inferred types, variance annotations and generic return types. Use `--type-level` for an independent source-only check. To verify a generic implementation against the emitted JS too, use `--generic`.

```sh
target/debug/ts-verify --type-level proofs/types/conditional.ts
target/debug/ts-verify --type-level proofs/variance/methods.ts
target/debug/ts-verify --generic proofs/generics/generic.ts
```

## Start with pure functions

`--pure` reads input domains and contracts from TypeScript and recovers the
executable program from the emitted JS. It proves isolation for every
procedure, including private helpers and postconditions.

```sh
target/debug/ts-verify --pure proofs/runtime/pure.ts --emit target/Pure.lean
target/debug/ts-verify --pure proofs/runtime/pure.ts --replay target/Pure.lean
target/debug/ts-verify --project --pure proofs/project/main.ts
target/debug/ts-verify --pure proofs/recursion.ts
target/debug/ts-verify --pure-text proofs/pureText/length.ts
target/debug/ts-verify --pure-text proofs/pureText/guarded.ts
target/debug/ts-verify --pure-text proofs/pureText/first.ts
target/debug/ts-verify --pure-text proofs/pureText/guardedIndex.ts
target/debug/ts-verify --harness --pure --jobs 1 --json
```

[The magnitude example](runtime/pure.ts) handles every value of
`bigint | null | undefined`. [The division example](runtime/pureFault.ts)
is also isolated, but at zero it throws while evaluating an argument
that the callee ignores. This refutes the contract and gives exit code 1.

[Recursive sums](recursion.ts) use induction over a single `bigint`
argument. Each recursive call takes `n - 1n` after the `n <= 0n` base case.
The proof assumes enough stack space for each input.

Use `--pure-text` for nonrecursive code that reads string `.length` or indexes within bounds.
Isolation then covers all inputs in the declared TS domains. In
[guarded.ts](pureText/guarded.ts), short-circuiting skips the read for
`null`. [first.ts](pureText/first.ts) skips `text[0]` for an empty string.
[guardedIndex.ts](pureText/guardedIndex.ts) checks both the type and the
length before reading the first UTF-16 code unit.
Running `--pure-text proofs/pureText/fault.ts` gives exit code 1
because the empty string refutes the claim that the length is positive.
See [independence from external state](Operations.md#independence-from-external-state).

## Templates and TSX

```sh
target/debug/ts-verify --require-js proofs/rawTemplate.ts
target/debug/ts-verify --jsx-contracts proofs/jsx/contracts.tsx
target/debug/ts-verify --jsx proofs/jsx/bodyContracts.tsx
target/debug/ts-verify --jsx --emit-js target/render.js proofs/jsx/render.tsx --emit target/render.lean
target/debug/ts-verify --jsx --match-js target/render.js proofs/jsx/render.tsx --replay target/render.lean
```

[The raw template example](rawTemplate.ts) checks that backslashes survive
without cooking the escapes. [The TSX example](jsx/render.tsx) uses a private
factory `h`. Lean checks attribute overwrites, child evaluation order and a
fragment, and proves the result is `22n * x + 50n` for every bigint input.
Choose fresh output paths. The last command checks the saved JS and replays
the certificate. See [the supported TSX fragment](Operations.md) for the
factory and property restrictions.

For [component contracts](jsx/contracts.tsx), place a matching `_ensures`
function after each implementation. `--jsx-contracts` checks every component,
including unused ones, and the renderer. Both `--jsx` and `--batch` recognize
this form automatically.

[reducerContracts.tsx](jsx/reducerContracts.tsx) combines a weighted reducer with nested component contracts. For an example of stateful name resolution in a classic JS script, run `--js-with proofs/scripts/inherited.js`.

## CommonJS projects and overloads

```sh
target/debug/ts-verify --namespace --project proofs/namespace/project/shop.ts
target/debug/ts-verify --batch --jobs 1 --project --namespace proofs/namespace/project/shop.ts
target/debug/ts-verify --commonjs --project proofs/commonjs/project/app.ts
target/debug/ts-verify --batch --jobs 1 --project --commonjs proofs/commonjs/project/app.ts
target/debug/ts-verify --overload proofs/overloads/route.ts
```

The [CommonJS entry](commonjs/project/app.ts) binds sibling modules with
`import alias = require("./name.js");`. The verifier follows these imports,
checks every implementation, contract and emitted JS module, and counts
[amounts.ts](commonjs/project/amounts.ts) once even though two paths reach it.
The [failing project](commonjs/project/bill.ts) exposes distinct counterexamples
in the private dependency and the entry.

For [overloads](overloads/overlap.ts), the result must belong to the declared
return type on the entire argument domain of each applicable signature.
The verifier checks the implementation signature separately.

## Verify types imported from a declaration file

```sh
v=target/debug/ts-verify
"$v" --import-types --emit-js target/invoice.mjs proofs/imports/invoice.ts proofs/imports/types.d.ts --emit target/Invoice.lean
"$v" --import-types --match-js target/invoice.mjs proofs/imports/invoice.ts proofs/imports/types.d.ts --replay target/Invoice.lean
"$v" --batch --jobs 1 proofs/imports/invoice.ts proofs/imports/fault.ts
```

[`invoice.ts`](imports/invoice.ts) uses `import("./types.js").Count` and
`Types.Nested.Rate` in annotations. The `--import-types` command places
the implementation and [`types.d.ts`](imports/types.d.ts) together in
an isolated directory for checking and emission. You can supply the
declaration from another directory. Batch mode uses the `types.d.ts`
next to the input.

The proof assumes that `./types.js` resolves to the supplied declaration.
Before copying either file, the verifier checks the original implementation
directory for `types.ts` and `types.tsx`. Both take precedence over
`types.d.ts` in this resolution mode. Either file causes rejection, even
when it is the implementation itself. This check follows file links and
uses the file system's case sensitivity. The compiler sees only the two
captured inputs under the verifier's own compiler options.

The [Lean proof](ImportTypeProgram.lean) links the declaration of each
type, the functions left after erasure and the contracts for all `bigint`
inputs. This includes the private helper `addFee`. In the
[counterexample](imports/fault.ts), `price(1n)` returns `3n` where the
contract requires `2n`. A counterexample certificate can still be saved.
The verifier withholds the JavaScript output.

## Verify a UMD library's public API

```sh
target/debug/ts-verify --umd proofs/umd/toolkit.ts proofs/umd/toolkit.d.ts
target/debug/ts-verify --batch --jobs 1 proofs/umd/equals.ts proofs/jsx/contracts.tsx
```

The [declaration](umd/toolkit.d.ts) and [script](umd/toolkit.ts) are
type-checked independently. Lean reads both files and the emitted JavaScript,
checks the exported names and arities on each loader branch, and verifies
the contracts of every factory function, including private helpers.
In batch mode the declaration is the sibling with the same stem and a
`.d.ts` extension. See the [host assumptions](Operations.md).

## Verifying emitted JavaScript

```sh
target/debug/ts-verify --require-js proofs/annotated.ts
target/debug/ts-verify --emit-js target/unique.mjs --require-unique --require-total-spec proofs/unique.ts --emit target/EmittedCertificate.lean
target/debug/ts-verify --match-js target/unique.mjs --require-unique --require-total-spec proofs/unique.ts --replay target/EmittedCertificate.lean
target/debug/ts-verify --require-js --equivalent proofs/unique.ts proofs/versions/refactor.ts
target/debug/ts-verify --require-js --refines proofs/versions/bounded.ts proofs/versions/increment.ts
```

The Rust compiler emits a fresh ESNext module with comments removed.
The verifier checks its JavaScript syntax without running it.
[JavaScript.lean](JavaScript.lean) reads all emitted functions, contracts
and type guards. It checks export visibility, declaration order, binding
form, parameter order and the parsed executable bodies. The original
signatures and local type annotations supply the types erased by emission.
A certificate contains both complete texts. The `javascript_invocation`
and `javascript_verdict` theorems relate all calls, including failed
ones, to the source interpreter.

Use one of the three JavaScript flags before the specification flags.
`--require-js` checks an in-memory snapshot. `--emit-js` also writes a
new `.js` or `.mjs` file on exit 0. `--match-js` requires a byte-for-byte
match with the fresh output. The latter also detects changes to whitespace
and comments. A mismatch gives exit 2. A counterexample gives exit 1 and
can still be saved in a Lean certificate. All three modes require direct
source interpretation.

[JavaScriptClient.lean](JavaScriptClient.lean) distinguishes internal calls
from external requests, which must use an exported name. The example
[Emitted.lean](examples/Emitted.lean) calls `next` until a target is reached.
For every starting value and target it proves the entire history and final
value. [JavaScriptIteration.lean](JavaScriptIteration.lean) gives a general
termination and call-count rule. On comparisons, `--require-js` also checks
that the two modules expose the same names for equivalence, or that all old
exports survive for refinement. [JavaScriptPublic.lean](JavaScriptPublic.lean)
transfers proofs for public callers. Even an unchanged implementation can
fail this comparison if it becomes private.

These are proofs about the particular ESNext outputs under the modeled
semantics. They assume valid JavaScript syntax, the documented built-ins
and typed inputs. They give no guarantee about other compiler options, the
full emitter or a specific JavaScript engine.
For background on operational semantics, see the [Japanese notes on
JSCert and JSRef](JSCert.ja.md).

## Verifying an entry and its dependencies

```sh
target/debug/ts-verify --project proofs/project/main.ts
target/debug/ts-verify --project --emit-js-dir target/fee-js --require-unique --require-total-spec proofs/project/main.ts --emit target/ProjectCertificate.lean
target/debug/ts-verify --project --match-js-dir target/fee-js --require-unique --require-total-spec proofs/project/main.ts --replay target/ProjectCertificate.lean
target/debug/ts-verify --project --require-js proofs/project/broken.ts
```

[main.ts](project/main.ts) subtracts the base price from the retail price.
Both call the same [amount.ts](project/amount.ts) helper. All four functions
have their own specifications. The fee is `1n` on every bigint input.
[broken.ts](project/broken.ts) reverses the subtraction. Its failure is
intentional. Unreachable files in the directory are excluded.

A function can be exported at its declaration or listed in a local
`export { f, g };` clause before or after the declaration. See
[prices.ts](project/prices.ts) and [listed.ts](project/listed.ts).
[LocalExports.lean](LocalExports.lean) checks that each listed name
identifies a single local value and has no duplicate export.

Use leading named value imports such as
`import { retail } from "./retail.js";`. The semicolon is required.
Each specifier denotes a sibling `.ts` file. File stems use ASCII letters,
digits, underscore and noninitial hyphens. The entry and dependencies must
be regular files. The import graph must be acyclic. Keep each implementation
and its `_ensures` in the same module. Value and type names must be unique
across the project. Type aliases are local to their defining modules.
Default, renamed, type-only and side-effect imports, re-exports,
package lookup and project-specific resolution options are unsupported.

A file may also start with a single namespace import such as
`import * as prices from "./prices.js";`. Use it only for immediate calls
such as `prices.addTax(x)`, with no spaces around the dot. The called names
must not occur independently in that file. Detached methods, computed keys
and shadowing are rejected. [ProjectAccess.lean](ProjectAccess.lean) checks
that only the receiver and dot disappear when resolving those calls. The
`project_qualified` and `emitted_qualified` theorems connect each used
member to its original tokens and its unique exporting module. See the
[two-hop example](project/qualifiedChain.ts) and the
[incorrect total](project/qualifiedBroken.ts).

```sh
target/debug/ts-verify --project --require-ecma --require-unique --require-total-spec proofs/project/qualifiedChain.ts
```

The verifier snapshots and type-checks the original modules together, then
checks the linked text separately. [ProjectModule.lean](ProjectModule.lean)
reconstructs imports from each original source. [ProjectGraph.lean](ProjectGraph.lean)
proves that the list contains exactly the modules reachable from the entry.
[ProjectProgram.lean](ProjectProgram.lean) checks that parsing with each
file's own type aliases gives the same functions as the linked proof.
Every call must be local or use a direct import of an exported function.
`project_checked` records these checks. `project_typed` covers every
reachable function, including private helpers. With both specification
flags, `project_decision` proves the contract answers true exactly on the
implementation result, for every typed candidate.

[ProjectCoverage.lean](ProjectCoverage.lean) connects every declaration to
its verification task. In a successful certificate, `project_implementation`
locates the matching postcondition in the same file and gives the result
and its specification for all typed inputs.

### Saving and checking a directory of modules

Choose one JavaScript option after `--project` and before the specification
flags. All three check freshly emitted ESNext modules with verbatim module
syntax. The certificate embeds every source and output with its module name.

| Option | Effect |
| --- | --- |
| `--require-js` | Check the output in the verifier's temporary workspace. |
| `--emit-js-dir NEW_DIR` | After successful verification, create a new directory and write one `.js` file per reachable module. |
| `--match-js-dir DIR` | Require precisely the same filenames and bytes as the fresh output. Extra or missing entries, subdirectories, symlinks and byte differences give exit 2. |

Use a trusted parent directory that already exists. Keep the certificate
outside the JavaScript directory. The verifier creates files exclusively
and never replaces an existing output directory. Writes are sequential.
An I/O failure can leave partial output. Avoid concurrent changes to these
paths and accept the directory only after exit 0. The example above also
uses `--replay` to detect source changes, even edits to comments removed
during emission.

[ProjectJavaScript.lean](ProjectJavaScript.lean) matches imports, exports
and bodies. [ProjectOutput.lean](ProjectOutput.lean) proves that the
re-read modules preserve each result and guard. [ProjectOrigin.lean](ProjectOrigin.lean)
lets `emitted_each` trace any output definition to its source and verified
task in a successful certificate.

### Calling the entry module from a Lean proof

The [project client](ProjectClient.lean) can request only exported
implementations and guards of the selected entry. A dependency such as
`retail.js` keeps its own exports. Importing `retail` in `main.ts` does
not expose it through `main.js`. This restriction describes calls through
the entry, without restricting direct access to other files on disk.

To check [examples/Project.lean](examples/Project.lean), compile the
trusted `ProjectCertificate.lean` generated above, then import it from
the example. Run from the repository root.

```sh
(
  cd proofs &&
  export LEAN_PATH="$PWD/../target" &&
  lean -j1 -DwarningAsError=true --root=../target -o ../target/ProjectCertificate.olean ../target/ProjectCertificate.lean &&
  lean -j1 -DwarningAsError=true examples/Project.lean
)
```

`Example.Fee.fees` proves that a finite list of inputs yields one reply of
`1n` per input, in order, and increases the total by the list length.
`reject_after_fee` proves that even after a successful call, a request
for a hidden name fails.

### Comparing projects

```sh
target/debug/ts-verify --project --equivalent proofs/project/main.ts proofs/project/reordered.ts
target/debug/ts-verify --project --require-js --refines proofs/project/main.ts proofs/project/reordered.ts
target/debug/ts-verify --project --require-js --equivalent proofs/project/main.ts proofs/project/hidden.ts
```

[ProjectVersion.lean](ProjectVersion.lean) compares all reachable
implementations and guards by name, including private helpers. Equivalence
requires matching signatures, equal behavior and the same entry exports.
Refinement preserves the old names and entry exports. For every typed
candidate, acceptance by the new contract must imply acceptance by the old
one. New helpers are allowed. Adding `--require-js` checks both sets of
outputs with [ProjectVersionOutput.lean](ProjectVersionOutput.lean).

[reordered.ts](project/reordered.ts) changes the import order and writes
the fee as addition of a negated value. Both comparisons succeed.
[hidden.ts](project/hidden.ts) computes the same fee but removes its export.
The last command exits with status 1 because an old caller can no longer
request `fee` through the entry. The comparison certificate records this
loss for both TypeScript and JavaScript.

## Does the specification determine the answer?

```sh
target/debug/ts-verify --require-unique proofs/unique.ts --emit target/unique.lean
target/debug/ts-verify --require-unique proofs/unique.ts --replay target/unique.lean
target/debug/ts-verify --require-unique proofs/ambiguous.ts
```

`--require-unique` requires independent source interpretation. After checking
each implementation, it compares **any two** candidate results of the
declared type for the same typed arguments. If the postcondition succeeds
with true on both, they must agree. A type predicate already fixes the
truth value. [Specification.lean](Specification.lean) combines this with
existence from the implementation to derive `source_unique` and
`source_exact`. At each valid input the postcondition accepts a candidate
exactly when it equals the actual answer. A rejected candidate can still
make the postcondition fault. The theorem `replacement` shows when a second
verified implementation with a stronger contract gives the same answers.

[unique.ts](unique.ts) characterizes magnitude by nonnegativity and a
choice of signs. [uniqueData.ts](uniqueData.ts) covers literal unions,
records, optional results and the empty array. Equality is equality in
the value model. It identifies all NaNs, distinguishes the signs of zero
and compares arrays by contents and records by their declared fields.
It does not express JavaScript object identity.

[ambiguous.ts](ambiguous.ts) passes the ordinary check. The last command
exits with status 1. `FileCorrect` holds, but a nonnegative result alone
admits both `0n` and `1n`, `result === 0` admits both signs of zero, and
fixing an ID leaves the label open. Each witness includes two distinct
typed values and proofs that both satisfy the actual specification.
[looseData.ts](looseData.ts) includes array and union examples. A failed
implementation also refutes the combined goal without establishing any
ambiguity. Inconclusive proof search alone gives status 2.

## Do the contracts always return a Boolean?

```sh
target/debug/ts-verify --require-total-spec proofs/ambiguous.ts
target/debug/ts-verify --require-unique --require-total-spec proofs/results.ts
target/debug/ts-verify --require-total-spec proofs/partialSpec.ts
```

`--require-total-spec` checks every well-typed call to each postcondition,
including candidates the implementation cannot return. A normal false
answer passes this check. [TotalSpecification.lean](TotalSpecification.lean)
derives `source_callable` for every source declaration, including predicates
and specifications. The first command succeeds despite the loose contracts.
The last command exits with status 1. In [partialSpec.ts](partialSpec.ts)
the actual answers pass and each postcondition is single-valued, but the
verifier exhibits division by zero, a failed conversion and an invalid
string index on other candidate answers. The witnesses contain all original
arguments followed by the candidate. A fault in the verifier's indexing
model can correspond to an out-of-range read returning undefined in JS.

[ambiguousLimits.ts](ambiguousLimits.ts) illustrates a different failure.
All specifications return a Boolean on all well-typed candidates, yet
three permit multiple answers at native length limits. Given a verified
function with an ambiguous contract, [Alternative.lean](Alternative.lean)
exhibits its actual result and another accepted result that the function
cannot produce on those inputs.

[partialLimits.ts](partialLimits.ts) gives three further counterexamples.
`clear` always returns the empty string. Its postcondition appends `"!"` to
the candidate before checking for emptiness. This exceeds the length limit
for a maximum-length candidate. The analogous array example uses `concat`.
In `keep` the failure depends on a maximum-length input and a different
candidate. In `guarded`, short-circuiting prevents the failure for every
candidate. [BoundaryFault.lean](BoundaryFault.lean) proves
`HasPostFault.different`, exhibiting a well-typed failing candidate and a
distinct verified output on the same inputs.

Both checks require independent source interpretation and can be combined.
In either order, the flags then require every contract to **decide** whether
the candidate equals the answer. The certificate gives `source_decision`
for every verified pair. [results.ts](results.ts) demonstrates this for a
division function returning a tagged record. [DivisionResult.lean](DivisionResult.lean)
proves that even at a zero dividend the reconstruction equation, strict
remainder bound and one sign test determine the quotient and remainder.

Results for both checks are tied to the declarations by
[SpecificationAudit.lean](SpecificationAudit.lean). A refuted file still
provides the per-function theorems. For example, `source_pair_decision`
can be applied to `safe` in [partialSpec.ts](partialSpec.ts) using its two
proved entries in `uniqueFindings` and `totalFindings`. Each list covers
all tasks in source order. Unknown entries do not justify positive claims.
When every task is classified, `unique_decided` and `total_decided` relate
the corresponding file goal to all statuses in its list.

[uniqueArrays.ts](uniqueArrays.ts) specifies both array length and each
element at the same index. [ArrayContract.lean](ArrayContract.lean) reduces
uniqueness to equality at an arbitrary in-bounds position. The length
check protects every access, including when testing an incorrect result.
[concat.ts](concat.ts) contrasts this with membership alone. For
`combine([], [0n, 0n])` the contract accepts both `[0n, 0n]` and `[0n, 1n]`.
Its implementation still satisfies the written contract.

## Comparing two implementations

```sh
target/debug/ts-verify --equivalent proofs/unique.ts proofs/versions/refactor.ts --emit target/EquivalentCertificate.lean
target/debug/ts-verify --equivalent proofs/unique.ts proofs/versions/refactor.ts --replay target/EquivalentCertificate.lean
target/debug/ts-verify --equivalent proofs/versions/preserveZero.ts proofs/versions/eraseSign.ts
```

Both files must independently typecheck and satisfy their own contracts
under direct source interpretation. [Equivalence.lean](Equivalence.lean)
matches implementations by name in both directions, including private
helpers. It requires equal signatures and equal model results for every
typed argument list. For type predicates it compares the input domains
and the Boolean result throughout that domain. Adding, removing or
renaming a function counts as a difference. Export visibility and the
behavior of postconditions on unused results are outside this comparison.
Signature equality uses the model's representation, including the order
of variants in a record union.

[refactor.ts](versions/refactor.ts) changes the order of declarations,
parameter names, function syntax, branching, expressions and specifications.
The first command proves `source_equivalent` for all five functions. The
`source_replacement` theorem from [EquivalentPipeline.lean](EquivalentPipeline.lean)
gives a corresponding chain of calls for any typed chain in the original
file. It preserves every intermediate value and the final result for all
typed inputs. The matched chain is unique and independent of the input.

[IterationComparison.lean](IterationComparison.lean) supplies induction
rules for comparing loops and recursive functions. Compare
[conditionalLoops.ts](conditionalLoops.ts) with [forOf.ts](versions/forOf.ts)
for changes to iteration syntax and conditions. [recursion.ts](recursion.ts)
and [recurrences.ts](versions/recurrences.ts) change the recurrence steps,
their caller, and one recursive function to a direct calculation.

A [client](Client.lean) can also reuse earlier answers, branch on a guard,
and choose the name and arguments of the next call from a previous result.
`source_clients` proves totality and contract satisfaction for well-typed
clients. In unique mode, `source_client_exact` characterizes their entire
execution histories by the contracts. A successful comparison proves
`source_preserves_client`, including the sequence of names, arguments and
responses. [Dispatch.lean](examples/Dispatch.lean) consumes the certificate
above and proves the two paths selected by `isText` for arbitrary strings
and bigints. These clients are well-founded trees written in Lean. A
separate TypeScript caller still needs its own verification.

[ClientLogic.lean](ClientLogic.lean) lets a caller prove a property using
every typed answer allowed by each individual contract. `source_property`
transfers that proof to the actual run. [WeakContract.lean](examples/WeakContract.lean)
uses the ambiguous contract of `nonnegative` twice. The sum plus one must
be positive. Even with both inputs zero, the specification alone cannot
force it to be one. In unique mode `source_property_iff` also gives the
converse for well-typed clients.

The last command exits with status 1. Both contracts allow either zero
sign. Given `-0`, [preserveZero.ts](versions/preserveZero.ts) returns
`-0` and [eraseSign.ts](versions/eraseSign.ts) returns `+0`.
[ComparisonProof.lean](ComparisonProof.lean) checks the witness and both
source executions. A failed search never justifies a proof. Status 2 means
the comparison was inconclusive or a file failed individual verification.
An emitted comparison certificate contains both complete source snapshots.

## Can callers reuse proofs about the old specification?

```sh
target/debug/ts-verify --refines proofs/versions/bounded.ts proofs/versions/increment.ts --emit target/RefinementCertificate.lean
target/debug/ts-verify --refines proofs/versions/bounded.ts proofs/versions/increment.ts --replay target/RefinementCertificate.lean
target/debug/ts-verify --refines proofs/versions/precise.ts proofs/ambiguous.ts
target/debug/ts-verify --refines proofs/partialSpec.ts proofs/versions/relaxed.ts
target/debug/ts-verify --refines proofs/versions/strictBounds.ts proofs/ambiguousLimits.ts
```

`--refines BEFORE.ts AFTER.ts` checks all the contracts in each file,
including any added helpers. Every original implementation must still
exist by name with the same signature. Guards must agree on their domain
and on all answers within that domain. As in the equivalence check, all
private helpers count and export visibility is outside the model.

[Refinement.lean](Refinement.lean) defines `Source.Refines after before`.
On every input and every typed candidate, if the replacement specification
successfully returns true, the original must also successfully return
true. This includes candidates that neither implementation produces.
Refinement is transitive. Given uniqueness of the original specifications,
`source_refined_results` gives equality of the implementations on the
original interface.

[bounded.ts](versions/bounded.ts) returns its input unchanged and permits
any increase from zero to two. [increment.ts](versions/increment.ts) uses
a new helper and specifies an increase of exactly one. In the resulting
certificate, `source_trace_subset` establishes inclusion of the allowed
histories of a typed client. `source_reuses_proofs` transfers a previously
proved property of a client to the new file. [Advances.lean](examples/Advances.lean)
uses only the old contract to bound the total increase by twice the number
of calls, for any number of calls. [RefinedClient.lean](RefinedClient.lean)
also covers clients that branch on intermediate answers.

[ClientIteration.lean](ClientIteration.lean) proves termination of clients
whose next call and stopping point depend on earlier responses. Each
round must preserve an invariant on the full history and decrease a
natural-number measure. A separate bound counts individual calls, so
a round may include several calls. [Until.lean](examples/Until.lean)
keeps calling `advance(x + 1n)` until it reaches a target. Write
`d = max(target - start, 0)`. The original specification guarantees
between `ceil(d / 3)` and `d` calls. The new specification determines
the exact count, `ceil(d / 2)`. To check this example with the locally
generated certificate from the first command above, run

```sh
(cd proofs && LEAN_PATH="$PWD/../target" lean -j1 --root=../target -o ../target/RefinementCertificate.olean ../target/RefinementCertificate.lean)
(cd proofs && LEAN_PATH="$PWD/../target" lean examples/Until.lean)
```

The last three comparisons exit with status 1. In the first case,
[ambiguous.ts](ambiguous.ts) accepts `1n` for `nonnegative(0n)` while
[precise.ts](versions/precise.ts) rejects it. In the second,
[relaxed.ts](versions/relaxed.ts) accepts `0n` for `unit(false)` while
[partialSpec.ts](partialSpec.ts) divides by zero on that candidate.
[RefinementProof.lean](RefinementProof.lean) checks the reason. The
`lost_client_property` theorem exhibits a property a caller can no longer
prove from the changed specification. In each example `--equivalent`
proves the implementations continue to agree on all inputs.

Comparing [strictBounds.ts](versions/strictBounds.ts) with
[ambiguousLimits.ts](ambiguousLimits.ts) produces three witnesses at
string length `2^53 − 1` or array length `2^32 − 1`. The certificate
proves the lengths without allocating the full sequences. It also proves
that the new contract of `onlyEmpty` preserves the original contract.

When there is a difference, [ComparisonAudit.lean](ComparisonAudit.lean)
gives each original declaration exactly one finding via `before_finding`.
Equivalence also covers the replacement file via `after_finding`. Only a
certificate with no unknowns contains `comparison_decided`, relating the
whole-file property to all the findings. A checked counterexample gives
exit status 1 even if a separate function is marked `comparison unknown`.
A failed proof with no counterexample gives exit status 2.

## Independent source interpretation

Lean reads every implementation and specification directly from the input
by default. `--require-source` makes this explicit. The verifier reports
status 2 and writes no certificate if any pair needs the Rust translation.
Only `--allow-translation` allows such pairs. It lists their names and
still checks every other pair directly. A failed equivalence proof always
prevents a verdict.

When the file is fully covered, each mode gives one of these theorems
in addition to the usual verdict.

```lean
theorem source_correct : Source.ProgramCorrect sourceText
theorem source_refuted : ¬ Source.ProgramCorrect sourceText
```

[SourceProgram.lean](SourceProgram.lean) defines this proposition with
just the original Unicode scalars as its argument. It reconstructs the
declaration list and the pairing of contracts, checks the signatures,
and quantifies over the lists of input values of exactly those types.
`source_complete` gives every declaration its unique corresponding task
and proof. A contract must receive the original arguments, then the
result. The implementation must return and the contract must return true.
[SourceResults.lean](SourceResults.lean) proves that each parameter domain
admits inputs, and for every such input there is a unique result for
which both evaluations succeed. A source-level counterexample includes
the typed arguments and the exact stage and cause of failure.

A successful full proof also includes `source_typed : Source.TypedProgram
sourceText`. [SourceTyping.lean](SourceTyping.lean) shows that every
successfully returned value is admissible at the declared result type and
that appending it to the inputs gives valid arguments for the postcondition.
`source_typed_results` combines this property with totality and uniqueness
for an arbitrary pair in the file. [ValueClosure.lean](ValueClosure.lean)
connects those constraints to binary64 representations, native array
lengths, element domains and the fields retained by structural projections.
The result constraint is a separate obligation even for a contract that
always returns true.

`source_native` forgets the type annotations and examines every payload
passed to the implementation and its postcondition. [NativeDomain.lean](NativeDomain.lean)
proves that each numeric value has a binary64 representation and each
array or text length round-trips through `Number` and `BigInt`. This covers
arrays of records as well. [NativeClient.lean](NativeClient.lean) extends
this to every request, answer and final result in a client history.
`source_native_clients` also covers histories that a weak contract allows
but the implementation never produces.

The certificate's `source_composition` theorem applies to an arbitrary
finite chain of calls. A [stage](Pipeline.lean) selects a verified pair and
an argument position for the previous output. The remaining arguments
can be any values of the declared types. The evaluator runs only the
implementations, and a separate relation describes the composition of
their contracts through all intermediate values. `Pipeline.append` joins
two compatible chains and `Pipeline.repeated` proves closure under any
number of repetitions when the input and output kinds match. This
theorem concerns client calls to functions within the verified file.

With `--require-unique`, [ExactPipeline.lean](ExactPipeline.lean) supplies
the converse. `source_post_iff` states that every allowed final answer
equals the result of running the chain. `source_trace` fixes all intermediate
values as well. `Pipeline.replacement` compares two chains, even of different
lengths, given a proof that the second chain's postcondition implies the
first's. [Iterations.lean](examples/Iterations.lean) uses the certificate
to show that `n` calls to `next` from any integer `x` have exactly the trace
`x + 1, …, x + n`, including the empty trace for zero calls. To check this
client using a fresh local certificate, run

```sh
target/debug/ts-verify --require-unique proofs/unique.ts --emit target/UniqueCertificate.lean
(
  cd proofs
  export LEAN_PATH="$PWD/../target"
  lean -j1 --root="$LEAN_PATH" -DwarningAsError=true -o "$LEAN_PATH/UniqueCertificate.olean" "$LEAN_PATH/UniqueCertificate.lean"
  lean -j1 -DwarningAsError=true examples/Iterations.lean
)
```

[direct.ts](direct.ts) exercises primitive type predicates and functions
on `boolean`, `bigint`, `number` and `string`. The source interpreter also
reads type aliases, primitive unions, finite string domains, structural
records, tagged unions, dense readonly arrays and the operations on them
described below. It handles conversions and built-ins including
`Object.is`, `Math.min`, `Math.max`, numeric predicates and
rounding. [literals.ts](literals.ts) covers subnormal values and decimal
ties. [ScalarSyntax.lean](ScalarSyntax.lean) parses the
bodies, [ScalarEval.lean](ScalarEval.lean) interprets the typed expressions
with local environments, and [ScalarCode.lean](ScalarCode.lean) provides
an encoding for syntax witnesses. The executable pass only suggests these
witnesses. Lean checks their decoding against the original input and
proves agreement with each translated expression for arbitrary arguments.

The source interpreter also handles acyclic direct calls, including
forward references and several levels of calls in [calls.ts](calls.ts).
[ScalarCalls.lean](ScalarCalls.lean) binds the arguments in order in
a fresh environment. [ScalarRecursion.lean](ScalarRecursion.lean)
proves that resolution preserves parameter kinds and propagates the first
argument fault. [callFault.ts](callFault.ts) exercises an unused argument
and two failures in opposite orders. [ScalarSequence.lean](ScalarSequence.lean)
reads UTF-16 indexing, length, string matching and slicing.
[LengthComparison.lean](LengthComparison.lean) proves agreement with
binary64 comparisons up to length 2⁵³. [EndIndex.lean](EndIndex.lean)
proves the rule for an index measured from the end at those lengths,
including failure for zero offsets and negative indices.

[ScalarFlow.lean](ScalarFlow.lean) checks the observations used in branch
refinements. [ScalarDomain.lean](ScalarDomain.lean) shows that refining a
union retains every reachable value. [ScalarCollections.lean](ScalarCollections.lean)
covers literals, spread, concatenation and callbacks, including indexed
quantification. [ScalarIteration.lean](ScalarIteration.lean) derives the
common left fold of an initialized `reduce` and a `for...of` loop while
preserving their evaluation order. [evaluation.ts](evaluation.ts)
demonstrates the difference between a false contract and an unsafe
access in the implementation or contract.

In mixed files [SourceSubset.lean](SourceSubset.lean) recomputes the
exact list of directly interpreted tasks. A successful verification
with a nonempty proper subset proves `Source.SubsetCorrect sourceText`
for those tasks. `subset_typed_results` gives the result guarantee for
every directly interpreted pair in the subset. A counterexample in this subset
refutes the same proposition.

## Contracts

For each function `f`, including private helpers, supply a specification
function `f_ensures`. Its parameters are the original parameters in order
followed by the return value, with matching types. It returns a boolean.
The suffix is reserved for specifications, which cannot call implementations
or one another. No precondition restricts the inputs. For example,

```ts
function abs(x: bigint): bigint {
    if (x < 0n) return -x;
    return x;
}

function abs_ensures(x: bigint, result: bigint): boolean {
    return result >= 0n && (result === x || result === -x);
}
```

Both functions must evaluate successfully for every input and the
postcondition must return true for the actual result. A weak specification
can still admit unintended behavior. For example, nonnegativity alone
would allow an implementation returning zero for all inputs.

[program.ts](program.ts) and [broken.ts](broken.ts) contain complete examples.
Supported declarations are plain named functions and top-level `const`
arrows, with optional export, required typed parameters and an explicit
return type. [arrows.ts](arrows.ts) mixes both styles. An arrow can have
an expression or block body. One declaration per statement is required.
Only closures can be initialized at module scope. Implementations can
call other implementations in any declaration order. Imports, top-level
effects, exceptions, async, assertions and external calls are rejected.
Bodies use returns, individual initialized `const` and `let` declarations,
if/else with returning branches or an early return, and conditional expressions.
An explicit local type annotation guides initialization, including
construction of a record used only in the body. [annotated.ts](annotated.ts)
also exercises array, union and literal-domain annotations. Each initializer
is evaluated even when the body never reads the local.
An initialized local `let` can be reassigned within its type. The verifier
evaluates each write in order, including a write overwritten before the
next read. [localWrites.ts](localWrites.ts) and
[localWriteFaults.ts](localWriteFaults.ts) exercise assignment, compound
assignment and short-circuiting in both implementations and specifications.
[localSteps.ts](localSteps.ts) uses prefix and postfix `++` and `--` as
statements on `bigint` and `number`. With binary64, two opposite steps can
change the sign of zero. [localStepFaults.ts](localStepFaults.ts) checks
the counterexample with `Object.is`. A complete update expression can
also initialize a binding or be returned. [stepValues.ts](stepValues.ts)
and [stepValueFaults.ts](stepValueFaults.ts) distinguish the old numeric
value of a postfix step from the new value of a prefix step. Intermediate
updates inside larger expressions are outside this reader.

Conditions, `Boolean(x)`, `!`, `&&` and `||` use JavaScript truthiness.
Strict equality and inequality compare like types and primitive unions.

| Type | Values and supported operations |
| --- | --- |
| bigint | Integers, decimal literals, unary negation, comparisons, +, -, *, / and %. Division truncates toward zero. Both division and remainder must have nonzero divisors on executed paths. |
| boolean | Both truth values and boolean logic. |
| string | Lists of at most 2⁵³ − 1 UTF-16 code units, including unpaired surrogates. Quoted literals, concatenation, comparisons, checked indexing, position-based search, slicing, code unit and code point reads. |
| number | Decimal, binary, octal and hexadecimal literals. Comparisons, unary negation, +, -, *, /, %, Number.isFinite, Number.isInteger, Number.isSafeInteger, Number.isNaN and Object.is on numbers. |

[arithmetic.ts](arithmetic.ts) verifies floating-point identities and
non-strict bounds. [signed.ts](signed.ts) distinguishes signed zeros
and [ratios.ts](ratios.ts) handles non-finite division and signed
remainders. [rounding.ts](rounding.ts) refutes four stronger properties
at `2^53`, the smallest positive subnormal and negative zero.

[conversion.ts](conversion.ts) uses `Number(bigint)`, `BigInt(number)`
and numeric lengths. [Conversion.lean](Conversion.lean) proves exact
conversion of integers with magnitude through 2⁵³, including the endpoint.
Safe integers have strictly smaller magnitude. Only finite integers can
be converted to bigint. Converting back preserves strict equality but
erases the sign of zero. [loss.ts](loss.ts) shows five counterexamples,
including a failed conversion while evaluating a postcondition.

[integral.ts](integral.ts) uses Math.trunc, Math.floor, Math.ceil and
Math.round. [Integral.lean](Integral.lean) proves that each selects the
unique integer in the corresponding interval on finite inputs. It covers
halfway values rounded toward positive infinity, the sign of zero,
infinities and NaN.

[math.ts](math.ts) uses Math.abs, Math.sign, Math.min and Math.max.
[Extremum.lean](Extremum.lean) proves the minimum and maximum rules,
including NaN propagation and the precedence of negative zero over
positive zero for minimum. It proves associativity, commutativity, and
that folding over two chunks separately yields the same extremum.

[literals.ts](literals.ts) includes decimal fractions, ties, overflow and
underflow. The parser can normalize a literal before the verifier sees
the AST. [Numeral.lean](Numeral.lean) uses the original token bytes and
checks the proposed encoding against rounding to nearest with ties to even.
Small decimal integers use a shorter proof of exact representability.

[text.ts](text.ts) compares strings, searches within a concatenation and
reads individual code units. [Text.lean](Text.lean) proves the order rule
for a proper prefix or the first differing unsigned code unit. The model
assumes standard built-in methods. A successful `s[i]` reads one UTF-16
code unit, including either half of a surrogate pair. An out-of-range
indexed read is a verification fault.

String searches take a string pattern and an optional position. Positions
count UTF-16 code units from the start. Finite fractions truncate toward
zero and positions clamp to the interval from zero to the string length.
An empty pattern matches even at the end. A failed `indexOf` or
`lastIndexOf` returns `-1`.

| Method | Meaning of the position | Omitted or `undefined` | `NaN` |
| --- | --- | --- | --- |
| [`indexOf`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.indexof), [`includes`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.includes) | Earliest allowed match start | 0 | 0 |
| [`startsWith`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.startswith) | Exact match start | 0 | 0 |
| [`endsWith`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.endswith) | Exclusive end of the match | Length | 0 |
| [`lastIndexOf`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.lastindexof) | Latest allowed match start | Length | Length |

[TextSearch.lean](TextSearch.lean), [TextBoundary.lean](TextBoundary.lean)
and [LastIndex.lean](LastIndex.lean) prove these rules. For instance,
`"aaaa".lastIndexOf("aa", 1.5)` returns `1`. The match overlaps the one
at zero and extends past the given position. Compare [textSearch.ts](textSearch.ts),
[textBoundary.ts](textBoundary.ts) and [lastIndex.ts](lastIndex.ts) with the
deliberate errors in [textSearchFaults.ts](textSearchFaults.ts),
[textBoundaryFaults.ts](textBoundaryFaults.ts) and [lastIndexFaults.ts](lastIndexFaults.ts).

The verifier requires one `number` argument for each of the following
methods. Fractions truncate toward zero and `NaN` selects position zero.
A negative integer or either infinity gives the out-of-range result.

| Method | At position 0 in `"😀"` | At position 1 | Out of range |
| --- | --- | --- | --- |
| [`charAt`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.charat) | `"\uD83D"` | `"\uDE00"` | `""` |
| [`charCodeAt`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.charcodeat) | `55357` | `56832` | `NaN` |
| [`codePointAt`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.codepointat) | `128512` | `56832` | `undefined` |

[TextUnit.lean](TextUnit.lean) proves the single-unit reads in
[textUnit.ts](textUnit.ts). [CodePoint.lean](CodePoint.lean) and
[codePoint.ts](codePoint.ts) cover valid pairs and unpaired surrogates.
`codePointAt` combines a pair only if the requested unit is the leading
surrogate and the following unit is a trailing surrogate. See
[textUnitFaults.ts](textUnitFaults.ts) and [codePointFaults.ts](codePointFaults.ts)
for incorrect contracts at these boundaries.

[NativeText.lean](NativeText.lean) enforces the length bound in
[ECMAScript 6.1.4](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-string-type)
on strings, including those in primitive unions, record fields and arrays.
It proves that the length converts to a number exactly. Exceeding the
bound during concatenation causes the model fault `textCapacity`, even
when an initializer's value is unused. [TextCapacity.lean](TextCapacity.lean)
supplies a maximum-length witness by existence and a length equation.
[textLimit.ts](textLimit.ts) uses it to distinguish a failure in the
implementation from one in the postcondition. The model assumes sufficient
resources and makes no prediction about an engine's allocation limits.
A literal string used as a record field type is limited to 2⁵³ − 2 units
to allow a longer valid witness in the structural inclusion proof.

[Quoted.lean](Quoted.lean) independently decodes quoted tokens in source
order, including repeated values and literals used in types. It proves
that the surrogate pair for a supplementary character reconstructs the
original code point. [quoted.ts](quoted.ts) covers escape sequences,
surrogates, line continuations and canonically equivalent strings with
distinct code units.

[division.ts](division.ts) specifies a quotient through the signed
remainder, and normalizes negative remainders. [Division.lean](Division.lean)
proves that successful division and remainder are equivalent to the
unique solution of the reconstruction, magnitude and sign conditions.
It also proves that the normalization specification selects the unique
nonnegative representative strictly below the absolute divisor.

For a type predicate, `x is T` is its own specification. Its single return
expression must agree with target membership in both directions on the
declared domain. [valid.ts](valid.ts) and [invalid.ts](invalid.ts) show
examples. Predicates support unions and intersections of the seven primitive
types and never. They combine `typeof x === "string"` and similar tests for
all standard typeof tags with `!==`, `!`, `&&`, `||`, parentheses and boolean
constants. In this domain `typeof x === "object"` selects exactly null.
Either operand order is supported for these comparisons. [presence.ts](presence.ts)
uses strict comparisons with null and undefined and tests such as
`x != null` and `undefined == x`. Loose equality is limited to these
nullish tests. A shadowed binding named `undefined` cannot supply the
global constant.
[GuardSource.lean](GuardSource.lean) independently reads the parameter
type, target type, parameter references and boolean expression from the
source. A guard obligation asserts correctness of the resulting predicate.
See [guards.ts](guards.ts) for examples with operator precedence and
escaped tags.
Ordinary functions can call a type predicate on a primitive or union input.
They can test a primitive union with typeof, compare its values, and return
a narrowed payload. [Value.lean](Value.lean) proves predicate correctness
on concrete payloads, including values of unbounded size, and proves the
success conditions for checked projections.

[flow.ts](flow.ts) narrows primitive unions across branches, early returns
and the right side of short-circuit operators. [Flow.lean](Flow.lean)
proves how strict null and undefined tests, typeof tests, verified guards
and Boolean combinations constrain the possible tags on each path.
An unrelated condition may give either answer. Lean checks every proposed
set of tags for coverage and still checks the payload at each projection.

[nullish.ts](nullish.ts) uses nullable inputs, primitive union return
types and `??`. At call and return boundaries the verifier checks membership
in the declared union. [Nullish.lean](Nullish.lean) proves that only null
and undefined select the fallback, and that a skipped fallback cannot
introduce a fault. This also covers falsy values such as zero and the
empty string.

[truth.ts](truth.ts) tests primitive values in conditions. [Truth.lean](Truth.lean)
characterizes all falsy primitive payloads and the possible truth values
of each primitive tag. Logical operators return the selected operand.
For example, `x && 100n / x` returns the original zero without evaluating
the division. Standard arrays and data records are truthy.

### Type annotations and runtime values

[indexedTypes.ts](indexedTypes.ts) uses `keyof` on records, including
tagged unions. [RecordKeys.lean](RecordKeys.lean) proves that the
result contains exactly the keys available on every admissible input.
Indexed access `T[K]` accepts one or more known keys. It preserves the
string discriminants or collects primitive value types across variants.
An array indexed by the type `number` yields its element type.
[indexedTypeFaults.ts](indexedTypeFaults.ts) covers an incorrect key
predicate and a wrong coordinate.

[inferElement.ts](inferElement.ts) extracts the element of a closed
readonly array with `T extends readonly (infer U)[] ? U : never` or
`ReadonlyArray<infer U>`. [The reader](ElementPattern.lean) scopes the
binder to the true arm. A primitive fallback or the original input is
allowed. A projection resolving to `never` cannot define a verified
parameter. [inferElementFault.ts](inferElementFault.ts) finds zero after
resolving both the parameter and the result.

[callableTypes.ts](callableTypes.ts) reads a single function or constructor
signature and projects its types with `Parameters<F>[i]`, `ReturnType<F>`,
`ConstructorParameters<C>[i]` and `InstanceType<C>`. A top-level alias
may use `typeof` on a local function with explicit annotations.
[CallableTypes.lean](CallableTypes.lean) distinguishes call signatures
from constructors and proves the origin and index of a selected parameter.
The signature uses required parameters with primitive or named types.
Overloads, generic signatures and explicit `this` are excluded. These
types disappear during emission and require no call to the declared
constructor. [callableTypeFault.ts](callableTypeFault.ts) selects the
second argument and fails at `0n`.

[tupleTypes.ts](tupleTypes.ts) uses numeric index types on named and
unnamed tuple aliases with primitive fields. [TupleIndex.lean](TupleIndex.lean)
proves the meaning of a fixed position, a final rest element and
`T[number]`. [tupleTypeFault.ts](tupleTypeFault.ts) exposes the
`undefined` alternative of an optional field. This projection concerns
type annotations. It does not establish that an array has a value at
a particular runtime index.

[templateKeys.ts](templateKeys.ts) combines finite string domains into
template literal types. Every substitution ranges independently over its
domain. [TemplateKeys.lean](TemplateKeys.lean) proves that the accepted
set contains exactly the concatenations, including collisions from
different substitutions. Products exceeding 128 combinations before
deduplication are rejected. See [templateKeyFault.ts](templateKeyFault.ts).

[mappedTypes.ts](mappedTypes.ts) uses finite mapped types. The
[reader](MappedKeys.lean) supports a uniform field type and copying a
record's fields with `[P in keyof T]: T[P]`. It also accepts finite
`Record`, `Pick`, `Omit`, `Readonly` and `Required` on the supported
single-row shapes. Key remapping and optional properties are outside
this fragment. See the [swapped-field counterexample](mappedTypeFault.ts).

[recordIndex.ts](recordIndex.ts) reads stable data properties by string
literal and computed key. [ScalarRecords.lean](ScalarRecords.lean)
proves the order of evaluation and successful lookup with a permitted
tag for every valid receiver and common key. A missing field is a
projection failure. Getter and proxy effects have separate
[operational models](Operations.md). [recordIndexFault.ts](recordIndexFault.ts)
refutes an assertion that ignores the selected axis.

[genericData.ts](genericData.ts) instantiates data aliases and interfaces with `bigint`, `boolean`, `string` or `number`. Examples include `Pair<bigint, boolean>`, `ReadonlyArray<bigint>`, `T | undefined` and `readonly T[]`. [Type substitution](TypeApplication.lean) is local to the declaration and preserves property keys such as the first `T` in `{ T: T }`. Bounds, defaults, nested applications and generic functions are outside this fragment. [A swapped field](genericDataFault.ts) produces a concrete record counterexample.

[interfaces.ts](interfaces.ts) uses interfaces with required data properties. Multiple earlier base declarations are combined by record intersection. The model assumes stable reads. Declaration merging, generic bases, methods and optional fields are outside this fragment.

[assertions.ts](assertions.ts) erases `as`, `satisfies` and prefix assertions on simple types, along with postfix `!`, preserving the value. In [assertionFaults.ts](assertionFaults.ts), `cast(undefined)` returns `undefined` despite the declared `string` result. With `--require-ecma`, the verifier [replays the emitted procedure](EcmaProjection.lean) and checks that its actual completion violates the declared result guarantee.

[sequence.ts](sequence.ts) evaluates comma operands, `void` and expression statements in order. The [negative examples](sequenceFaults.ts) test faults in discarded operands. Unary `+` in a directly verified expression accepts a `number`. Empty statements and `debugger;` proceed to the next statement under the assumption that no debugger is attached.

### Bit operations and BigInt powers

[bitwise.ts](bitwise.ts) uses signed BigInt operations, shifts in both
directions and exponentiation. [bitwiseNumber.ts](bitwiseNumber.ts)
checks 32-bit conversions and masked shift counts, including `>>>`.
[compoundBits.ts](compoundBits.ts) checks compound assignments in a fold.
[BigPower.lean](BigPower.lean) preserves operand evaluation order, handles
`0n ** 0n`, and distinguishes a negative exponent from a failure computing
either operand. The rules follow [ECMA-262 numeric operations](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-bigint-type)
and [exponentiation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-exp-operator).

[Search.lean](Search.lean) skips an oversized candidate shift or power
using a 65,536 threshold on shift magnitude and operand or estimated result
size. This limit applies to the optional witness search. The kernel checks
the original operation and its full declared domain or a concrete failure.
A search miss without a proof leaves the obligation open.

### Finite domains, records and iteration

[switch.ts](switch.ts) uses string literal unions as parameter and return
types. Named type aliases must be closed and non-generic. `switch` tests
strings against literal case labels. Every case contains a return or one
returning block. There is no fall-through. An optional default comes last.
[Switch.lean](Switch.lean) proves selection of the first matching arm and
that success without a default implies a match.

[records.ts](records.ts) models data-only records with required, stable
fields. Fields are primitive scalars or fixed string or boolean literals.
Each pair of variants must have a shared key with incompatible values
or types. The distinguishing property can vary between pairs.

[intersections.ts](intersections.ts) combines aliases, unions and intersections
such as `Stamp & (Charge | Memo)`. [RecordMeet.lean](RecordMeet.lean) and
[RecordIntersection.lean](RecordIntersection.lean) prove that the computed
alternatives model exactly the objects satisfying both operands. Inconsistent
alternatives are discarded. A completely empty type cannot be used as a
record domain.
[RecordRows.lean](RecordRows.lean) represents the variable
fields of a variant as a product. [RecordSchema.lean](RecordSchema.lean)
uses a nonempty sum of these products. The certificate checks that each
object has a unique representation. When one tag identifies every
variant, it also relates the tag to its constructor. Missing fields fail
checked access. These input views exclude getters, proxies and mutable or
inherited behavior. Unobserved extra fields are irrelevant.

[results.ts](results.ts) constructs and returns records. Object literals at
function boundaries must match the exact properties of a declared variant.
Named initializers and shorthand properties are evaluated in source order.
Each accessor has a certificate theorem stating exactly which variants
provide its property. Methods, spread, computed keys, `__proto__`
initializers and object identity tests are unsupported.

[structural.ts](structural.ts) passes existing records to functions accepting
fewer fields, returns a narrower view, and widens string and boolean tags.
[Structural.lean](Structural.lean) proves that its field check accepts
exactly when every object satisfying the source fields also satisfies
the target fields. [RecordUnion.lean](RecordUnion.lean) extends this
result to unions. A boolean field can be covered by separate alternatives
for true and false. Every failure of the inclusion check has a counterexample
with valid payloads. The generator handles direct projections and can
split on several booleans as in [booleanProjection.ts](booleanProjection.ts)
and [flags.ts](flags.ts). The ordinary TypeScript check still has to pass.
The semantic inclusion test is specific to the model and may accept
some inclusions rejected by TypeScript.

[RecordProjection.lean](RecordProjection.lean) proves that the projected
fields form a sublist of the input view in canonical key order and keep
the same values. When alternatives are mutually exclusive, projecting to
the same type gives the original value. A direct projection also agrees
with a projection through an intermediate type. Each certificate checks
exclusivity, each conversion and every such triangle of total projections
in the file.
[ScalarRecords.lean](ScalarRecords.lean) reads the schema from the typed
expression and evaluates field initializers in the order written.

[Discriminant.lean](Discriminant.lean) relates filtering a list of variants
to evaluating a condition on a concrete object. For literal fields, when
the test can be decided for every variant, the true and false branches
form an exact disjoint partition. A later field can be absent on a path
where short-circuit evaluation skips its test.

[discriminated.ts](discriminated.ts) uses a shared `value` property whose
type depends on the variant. [RecordFields.lean](RecordFields.lean)
proves that the computed set of primitive tags is exactly the set
reachable from valid payloads. It separately proves when every possible
input has the property. [RecordFlow.lean](RecordFlow.lean) tracks the
candidates for each binding across literal comparisons, negation, truth
tests, `&&`, `||`, conditional branches and string switch arms. Unknown
tests retain the candidates. [RecordObservation.lean](RecordObservation.lean)
proves that the selection keeps all observable possibilities. [fieldFlow.ts](fieldFlow.ts)
combines `typeof` on a field with tag and payload tests, including comparisons
whose result depends on the input. The term checks each narrowed field at
execution. [discriminatedFault.ts](discriminatedFault.ts) illustrates a
fault and a false postcondition on different variants.

In [variants.ts](variants.ts) a return and a call pass a variable to a
type that accepts only the variants remaining on that branch.
[RecordCoercion.lean](RecordCoercion.lean) checks static coverage of these
variants, then tests the active one when the variable is used.
[RecordCoverage.lean](RecordCoverage.lean) proves that for an exact
discriminant test the check is equivalent to successful conversion
preserving the fields and validity on every input reaching that branch.
If the check fails, there is a valid input reaching the branch whose
fields cannot satisfy any target variant.

The `applyAll` example handles a dense, stable `readonly T[]` in order.
Elements and accumulators can be bigint, string, boolean, number or a
record. In the prefix induction rule the accumulator starts at the first parameter or a
closed expression. Iterate over the array with `for (const item of items)`.
Each iteration can read the current accumulator and element, store
intermediate values in local constants and update the accumulator.
The implementation returns the accumulator. A contract can compare its
independently computed scalar accumulator with the result using strict
equality. Numeric contracts can also use `Object.is`, which is reflexive
on NaN and distinguishes the signs of zero.
Alternatively, a normal postcondition can serve as a loop invariant. In
[invariants.ts](invariants.ts), `countFrom` adds one per element, and the
contract requires `result === initial + BigInt(xs.length)`. The proof
checks the empty prefix and preservation when processing one more element.
[Fold.lean](Fold.lean) proves the contract for all list lengths by induction.
For each loop using this rule the certificate proves that processing two
successive chunks is equivalent to processing the concatenation, and that
the contract holds for the state at every prefix of that same execution.
[indexLoops.ts](indexLoops.ts) also supports a counted loop of the form
`for (let i = 0; i < xs.length; i++)`. The updates `++i`, `i += 1` and
`i = i + 1` are equivalent. `xs[i]` denotes the current element. A fold
can also use `i` as a number, in `BigInt(i)` or in `ys[i]`. A read from
another sequence requires a proof of its bounds. The body cannot write
the counter, replace the array or change the bound. [IndexLoop.lean](IndexLoop.lean) proves that
binary64 comparison, indexing and increment have the same behavior as
successive fold steps for every native length. Each `indexedN` theorem
connects that execution to the source interpreter, including the initial
state, the first failing update, and the optional final contract check.
[indexFault.ts](indexFault.ts) exercises division by zero and a wrong sign.

[whileLoops.ts](whileLoops.ts) places the counter and accumulator in two
`let` declarations, in either order, before `while (i < xs.length)`. A
unit increment must be the last statement in the body. A `continue` that
could bypass that increment is unsupported. [WhileLoop.lean](WhileLoop.lean)
proves that a successful run on an array of length `n` needs exactly
`n + 1` tests, including the one at termination. The final counter equals
`n`. [whileExit.ts](whileExit.ts) uses it in the result and in a
postcondition. [whileFaults.ts](whileFaults.ts) shows that a subscript
using the final counter is out of range. A fault in the update remains
observable even if the return expression discards the accumulator.

[capturedLoops.ts](capturedLoops.ts) reads immutable arguments in the
initializer, the step and the return expression. [CapturedLoop.lean](CapturedLoop.lean)
proves the operational semantics of the traversal and characterizes the
first fault, including failure to initialize. Splitting a run keeps all
arguments fixed, including the entire original array. The `portions`
contract uses a different running state. The proof applies `fold_project`
from [FoldObservation.lean](FoldObservation.lean) to maintain the equation
`remaining = budget - accumulated` through each update. An empty array
never executes a read of `xs[0]` inside the step. [capturedLoopFaults.ts](capturedLoopFaults.ts)
shows the difference between the original input and the running state.

[loopGuards.ts](loopGuards.ts) checks multiple early returns before the
initializer. [positionLoops.ts](positionLoops.ts) uses the exact position
in the body. The dot product guards its second array with a length check.
[positionLoopFaults.ts](positionLoopFaults.ts) omits that check and also
shows why a computed subscript such as `xs[i + 1]` needs its own proof.

```sh
target/debug/ts-verify --require-unique --require-total-spec proofs/capturedLoops.ts
target/debug/ts-verify --equivalent proofs/positionLoops.ts proofs/indexedReduce.ts
target/debug/ts-verify --equivalent proofs/whileLoops.ts proofs/positionLoops.ts
```

Both forms support successive accumulator assignments, including `+=`,
`-=`, `*=`, `/=`, `%=`, and the Boolean updates `&&=` and `||=` when
the operand types allow the operation. [conditionalLoops.ts](conditionalLoops.ts)
uses conditional updates and a guard followed by `continue`. A skipped
step cannot fault in the update. [GuardedLoop.lean](GuardedLoop.lean)
proves equivalence to filtering first for a total condition that depends
only on the element. A guard with `continue` can precede more steps.
A final conditional can update the accumulator once in either arm.

[loopSteps.ts](loopSteps.ts) keeps a snapshot across two writes,
guards a quotient and remainder, and uses short-circuit assignments.
[LoopSequence.lean](LoopSequence.lean) proves that folding with `||=`
or `&&=` from the appropriate identity has the same observable result
as `some` or `every`, even for a partial predicate. Local initializers
run eagerly. [loopStepFaults.ts](loopStepFaults.ts) detects division by
zero in a discarded write and an unused constant, and distinguishes
two different update orders. Custom iterators, sparse arrays, arbitrary
loop bounds and mutation of the input array are outside this loop model.

[collections.ts](collections.ts) verifies a string minimum, line
concatenation, boolean conjunction and a floating-point summation with
fixed evaluation order. [NumericClosure.lean](NumericClosure.lean)
proves that all modeled numeric operations preserve representability.
The loop proof verifies this invariant at every step. Number fields in
records and array elements have the same validity conditions as direct
number parameters, including in counterexamples.
[range.ts](range.ts) uses a record as the accumulator and proves both
endpoints bound all values and originate in the input or initial state.

[reduce.ts](reduce.ts) uses the native `items.reduce(step, initial)` with
a named, verified two-argument function. [Reduce.lean](Reduce.lean) proves
that an initialized reduction has the same evaluation as a left fold.
[initial.ts](initial.ts) also handles a closed initializer, as in
`items.reduce(add, 0n)`. [Initial.lean](Initial.lean) proves that the
initializer is evaluated even for empty input. It is evaluated just once
when processing successive chunks. Reduction without an initializer is
unsupported.

[inlineReduce.ts](inlineReduce.ts) uses expression-bodied arrows with
two inferred parameters, the accumulator and the current element. A
step may capture arguments such as a scale factor. [InlineReduction.lean](InlineReduction.lean)
describes the bindings. The receiver is evaluated before the initializer
and both must succeed before any step runs. In [reduceFaults.ts](reduceFaults.ts),
`receiver([0n])` fails in the map before it can read the missing `xs[1]`,
whereas `receiver([])` fails in the initializer.

An optional third parameter receives the zero-based index. With it,
[indexedReduce.ts](indexedReduce.ts) computes a weighted sum, a count, a
universal test and a dot product guarded by a length comparison.
[IndexedReduction.lean](IndexedReduction.lean) proves that splitting
the input preserves the result and first fault if the suffix resumes
at the length of the prefix. [FoldObservation.lean](FoldObservation.lean)
restricts the step proof to positions that actually occur and relates
the accumulator to a filter's length or a quantified predicate.
[indexedReduceFaults.ts](indexedReduceFaults.ts) includes a division
that fails exactly at the second element.

[FoldTransform.lean](FoldTransform.lean) proves that if a map or filter
callback succeeds on all the elements, it can be combined with the
following fold while preserving its result or first fault. Compare
[aggregates.ts](aggregates.ts) with [versions/fused.ts](versions/fused.ts)
to verify this transformation on three sums with captured parameters.

```sh
target/debug/ts-verify --equivalent proofs/aggregates.ts proofs/versions/fused.ts
```

[extrema.ts](extrema.ts) specifies that a maximum bounds every candidate
and is itself a candidate. Its `width` function uses the verified maximum
and minimum contracts to bound the difference between any array element
and the initial value. Specifications can use the built-in `xs.every`
and `xs.some` methods with an expression-bodied arrow predicate taking
one or two inferred parameters. The same predicate syntax works in implementations
and in `find` and `findIndex`, including captured parameters.
[Indexed.lean](Indexed.lean) proves the relation to every in-bounds
position in the original sequence.
[Quantifiers.lean](Quantifiers.lean) proves the
membership rules and short-circuit evaluation, including partial predicates.

[transform.ts](transform.ts) and [ledger.ts](ledger.ts) return readonly
arrays. Implementations can call the native `map` and `filter` methods
with a named unary function of the matching element type. Its contract is
verified as part of the same file. [Transform.lean](Transform.lean) proves length and positional
correspondence for mapping and order, membership and occurrence counts
for filtering. [Composition.lean](Composition.lean) proves the conditions
under which combining consecutive operations preserves the first fault.

Inline arrows in implementations and postconditions can capture the
surrounding arguments. [inline.ts](inline.ts) translates a list by a
constant, filters by a threshold, changes element types and composes
filtering with mapping. [EagerQueries.lean](EagerQueries.lean) proves
that a subsequent `some` or `every` can be interleaved with the traversal
when the first callback succeeds on every element. It proves a difference
if the first element is decisive and a later transformation fails. For
example, in [inlineFaults.ts](inlineFaults.ts), `eagerMap([1n, 0n])` fails
in the second division before the call to `some`.

The optional second parameter in arrows passed to `map`, `filter`, `some`,
`every`, `find` and `findIndex` is the zero-based position in the receiver.
[IndexNumber.lean](IndexNumber.lean) proves for every native length that
the same position is observed as a binary64 number, as a bracket key and
after conversion to `BigInt`. [positions.ts](positions.ts) uses all three,
including a length check before reading another array at the same position.
[IndexedTransform.lean](IndexedTransform.lean) specifies which element is
passed at each position. [indexedSelection.ts](indexedSelection.ts)
tests equality with the position in the original array before filtering.
[positionFaults.ts](positionFaults.ts) illustrates unchecked access to
another array, a one-based index and a division by the first index.

[decision.ts](decision.ts) uses named callbacks or the native Boolean
function in array methods. The verifier applies the truth conversion to
results used by filter, every and some. [Decision.lean](Decision.lean)
characterizes the first decisive element or first fault. It proves the
duality of every and some on partial predicates and relates both to the
length of a successfully filtered array.

[membership.ts](membership.ts) and [Membership.lean](Membership.lean)
distinguish strict equality, primitive `Object.is` and array `includes`.
[find.ts](find.ts) uses `indexOf`, `find` and `findIndex`. [Locate.lean](Locate.lean)
proves that the returned value and position belong to the first match,
all preceding callbacks returned false, and a failed callback cannot be
mistaken for a missing value. Missing results are `undefined` for `find` and
`-1` for `indexOf` and `findIndex`. Record identity comparisons are unsupported.

[arrayMembership.ts](arrayMembership.ts) and [ArrayMembership.lean](ArrayMembership.lean)
cover the optional `fromIndex` on dense arrays of primitive elements.
[`includes`](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-array.prototype.includes)
uses SameValueZero and can find `NaN`. [`indexOf`](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-array.prototype.indexof)
uses strict equality, so it never finds `NaN`. Both accept either sign of
zero when searching for zero. The search starts at zero if `fromIndex` is
omitted, `undefined` or `NaN`. Finite fractions truncate toward zero. A negative integer start
counts from the end, clamped at zero. A start at or beyond the length
leaves no elements to search. The first match retains its original array
index, so `["a", "b"].indexOf("b", -1)` is `1`.
[arrayMembershipFaults.ts](arrayMembershipFaults.ts) tests mistaken
equality rules, relative results and failures while evaluating arguments.

[earlyReturn.ts](earlyReturn.ts) searches with either `for...of` or a
counted loop. Its body contains a single conditional return, followed by
a fallback return outside the loop. The test may read the current element
and other parameters. A counted loop may use the current position itself
in the selected return. [EarlyReturn.lean](EarlyReturn.lean) proves the
result for a successful prefix followed by a match or a fault, as well as
the case of no match. [FirstLoop.lean](FirstLoop.lean) checks the actual
counter, including that a match exits before the increment.
[SearchResult.lean](SearchResult.lean) relates the return to the native
queries in [versions/queries.ts](versions/queries.ts). The two files
also pass `--equivalent`.

In [guardedSearch.ts](guardedSearch.ts) the first nonzero element is a
safe divisor. The second contract only specifies whether the result is
nonnegative, which allows both NaN and −1 on the empty array.
[earlyFaults.ts](earlyFaults.ts) has faults in the condition, the matching
return and the fallback, and an off-by-one error.

[arrays.ts](arrays.ts) shows checked indexing with `xs[k]` and
`xs[xs.length - k]`. Here `k` is a nonnegative 32-bit integer literal.
Direct length comparisons with these literals and `BigInt(xs.length)`
also work for strings. The conversion assumes the standard BigInt built-in.
String lengths count UTF-16 code units. [Index.lean](Index.lean) proves
the bounds checks agree with optional list lookup. Every executed array
access must be in bounds, even when JavaScript would return undefined.

[lookup.ts](lookup.ts) takes an arbitrary number as a dynamic index.
[Position.lean](Position.lean) proves that `xs[i]` succeeds exactly at
nonnegative integral positions below the length. It derives the meaning
of `Number.isInteger(i)` and `i < xs.length` from the binary64 fields,
including NaN, both signs of zero, fractional values and infinities.

[at.ts](at.ts) uses `at` on strings and scalar arrays. [Relative.lean](Relative.lean)
proves the rule for positions relative to either end and agreement with
successful checked indexing. Out-of-range `at` returns undefined.
[slice.ts](slice.ts) uses array and string slice and string substring.
[Slice.lean](Slice.lean) proves position and length laws, and recovers the
original input by adjoining slices taken at the same cut.

[concat.ts](concat.ts) constructs dense arrays with literals, array
spread and concat. [NativeArray.lean](NativeArray.lean) bounds array
inputs by the maximum native length of 2³² − 1. It checks the length
assignment performed by [concat](https://tc39.es/ecma262/multipage/indexed-collections.html#sec-array.prototype.concat)
under [ArraySetLength](https://tc39.es/ecma262/multipage/ordinary-and-exotic-objects-behaviours.html#sec-arraysetlength).
[Array literals](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-runtime-semantics-arrayaccumulation)
define properties individually. Only the prefix with
[array index keys](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#array-index)
contributes to length. Other properties are unobservable in this fragment.
The verifier rejects holes, spread of custom iterables, and access outside
the length via brackets. [overflow.ts](overflow.ts) shows both kinds of
failure at the limit. The certificate proves a suitable array exists by
using a repeated element without allocating billions of entries.

### Recursion

[recursion.ts](recursion.ts) gives recursive summations, independent
closed-form specifications and a caller using both. A recursive function
takes a single bigint `n`, returns a bigint, starts with a nonrecursive
`if (n <= 0n) return ...;`, and recurses on `n - 1n`. Other call cycles
are rejected. [Countdown.lean](Countdown.lean) proves that the nonnegative
part of the input decreases and supplies an induction rule for the
contract. [RecursiveSyntax.lean](RecursiveSyntax.lean) checks that
replacing the previous term with the predecessor call reconstructs
the original step. [ScalarRecursion.lean](ScalarRecursion.lean)
proves uniqueness of the solution of these equations over every integer.
Callers can use the proved contracts. The model assumes
unbounded resources, including stack space.

[Calls.lean](Calls.lean) checks each file's ordinary call edges and
countdown functions against its declarations. It proves that every call
target is bound after initialization and that the relation of nested calls
is well-founded. An ordinary call decreases the position in the dependency
order. A countdown call decreases the nonnegative part of its argument
while the position is unchanged. The certificate proves that every callee
has a verified contract or predicate. This concerns the extracted call
graph and assumes calls start after the module finishes loading.

## What the theorem covers

1. The [Rust frontend](../crates/verify/src/program.rs) uses the tsc-rs
   parser, validates the entire file and resolves locals and calls.
   The release compiler checks the same UTF-8 snapshot under strict module
   semantics in isolation from project configuration. Compiler-recognized
   diagnostic suppressions and external references are rejected. User code
   is never run. Before pairing specifications, the frontend records all
   declarations, including private functions. [Coverage.lean](Coverage.lean)
   checks that each declared function occurs exactly once in a proof
   obligation, guards stand alone, and each contract name is formed by
   appending `_ensures` to the implementation name. Every positive
   certificate includes a `verified_declarations` theorem about this list.
   [Source.lean](Source.lean) and [Surface.lean](Surface.lean) perform an
   independent lexical pass over the original input. They check the
   ordered list of top-level names, binding forms, parameter names
   and predicate flags. [Quoted.lean](Quoted.lean),
   [BigToken.lean](BigToken.lean) and [NumberToken.lean](NumberToken.lean)
   tie each UTF-16 string, bigint magnitude and rounded numeric literal
   to its occurrence in the file, including non-decimal literals in
   [radix.ts](radix.ts).
   [SourceSites.lean](SourceSites.lean) and [SourceCalls.lean](SourceCalls.lean)
   reconstruct calls and named callbacks, check the recursive arguments
   and relate the resulting call relation to the termination proof.
   The `verified_source` theorem links each such binding to its unique
   verified task. [source.ts](source.ts) includes a local constant,
   Unicode and escaped names, and apparent declarations inside comments
   and strings.
2. [Outcome.lean](Outcome.lean) defines partial evaluation. `Meets` means
   there exists a returned value and the specification returns true on it.
   Lean proves the executable check equivalent to this proposition and
   proves the evaluation laws for sequencing, short-circuiting, conditionals
   and division. [Translation.lean](Translation.lean) gives the typed
   expressions two interpretations. Option-valued evaluation models each
   expression's result directly. A second interpretation tracks faults
   and supplies proof obligations. Each constructor proves they agree.
   Every certificate checks the equivalence for each implementation
   and specification before using it in the theorem about the file.
   [Execution.lean](Execution.lean), [Effects.lean](Effects.lean) and
   [Iteration.lean](Iteration.lean) relate fault reporting to sequential
   evaluation with `Except`. They cover left-to-right evaluation, selected
   branches and the first failing callback after a successful prefix.
   [Judgment.lean](Judgment.lean) proves that acceptance is equivalent to
   specification satisfaction. An implementation fault, a contract fault
   and a false postcondition have separate characterizations. In particular,
   a contract fault requires the implementation to have returned a value.
3. [Number.lean](Number.lean) models binary64 comparison by signed
   magnitude rank. [Signed.lean](Signed.lean) retains the sign of zero
   separately. Its representation theorem proves that valid values
   coincide with the images of binary64 bit patterns. NaN payloads are
   unobservable. Direct number parameters range over all valid values.
   [Binary64.lean](Binary64.lean) proves correspondence with the field-wise
   comparison rules for all signs, exponents and fractions. [Rounding.lean](Rounding.lean)
   proves that rounding selects the unique nearest magnitude with ties
   to even. [Arithmetic.lean](Arithmetic.lean) connects addition and
   subtraction to the field-wise specification in exact units of 2⁻¹⁰⁷⁴.
   [Product.lean](Product.lean) proves the corresponding result for
   multiplication, including underflow, overflow and zero times infinity.
   [Quotient.lean](Quotient.lean) covers division, signed remainders
   and zero divisors. The exact finite remainder is representable.
4. [Predicate.lean](Predicate.lean) proves the tag-based search sound and
   complete for its language. For ordinary functions [Search.lean](Search.lean)
   only proposes witnesses from bounded samples. The [certificate
   generator](../crates/verify/src/proof.rs) requires an independent proof
   of each reported witness or a universal proof covering every implementation.
   Lean checks the conjunction or its negation with warnings treated as errors.
   The verifier audits the axiom dependencies of every reported refutation,
   even when an earlier counterexample suffices to refute the file.
5. `FileCorrect` uses the typed Lean terms for pairs listed under
   `Contracts using the Rust translation`. For those pairs the translation
   remains trusted. `Source.ProgramCorrect` requires every pair to use the
   independently read source. Both modes rely on the general TypeScript
   syntax and type checks, the models and their correspondence to
   JavaScript. Typed callers, ordinary immutable bindings, the standard
   built-ins and sufficient stack, memory and engine capacity are assumed.
   The optional output check covers the particular generated modules.
   General emitter correctness, the JS engine, external dependencies and
   arbitrary TypeScript programs are outside the theorem.

## Regression checks

[GitHub Actions](../.github/workflows/verify.yml) builds the two compilers and
`ts-verify` once per run. Five suites cover the external-tool Rust tests, the
full `--check` audit, the syntax, type and contract harness, the Node.js
differential suite and [single-module and linked certificate profiles](interop/README.md).
Rust runs with `RUST_TEST_THREADS=1`. Three runners partition Cargo's current
list of ignored tests by estimated duration and compare assigned names with
passing tests. Each artifact contains the complete assignment in `plan.json`.
New verifier tests enter the partition automatically. Outside the verifier,
the Rust job lists every ignored case in the workspace. The gate compares that
list with the names of passing tests reported by the corpus job. A missing,
duplicate or unexpected case fails the gate even if the totals agree.

Each Lean process uses `-j1`. On GitHub the type and contract harnesses
and `--check` use up to four workers. For the full audit, the registry groups
independent Lean modules by import depth. All modules at one depth finish
before the next depth starts. Each module writes its own output in a fresh
build directory. Fixture workers have private directories and share only
immutable libraries compiled for that invocation.
The harness checks case identity, input hashes and ordering across all three
stages. Local `--check` uses one worker by default and accepts `--jobs N`
for 1–64 workers.
The job summary reports counts, latency, throughput and peak RSS for a single
child process. Claim throughput includes the initial build. Download
`verify-harness-*` and `verify-node-*` for individual cases, known engine
differences and timings. For a comparison across worker counts, the matching
`*.results.json` files keep the case order, decisions, input hashes and Lean
call counts and omit per-case timings.
A failed or skipped required job blocks the gate.

For individual checks in a development checkout, the corresponding commands are

```sh
RUST_TEST_THREADS=1 cargo test --locked -p tsc-rs-verify
RUST_TEST_THREADS=1 cargo test --locked -p tsc-rs-verify -- --include-ignored
target/debug/ts-verify --proof-only
target/debug/ts-verify --check
```

The first command needs only Rust. The second includes Lean and CLI tests.
Within the Rust test process, repeated proof and search files can share a
library prefix built from the same bytes in that run. Lean still checks each
generated body, including its axiom audit, in a fresh directory. This
[test optimization](../crates/verify/src/proof/library/test_cache.rs) leaves
standalone replay, the CLI and the `--check` path unchanged.

The fixture checks in `--check` verify every successful program under both
additional goals, including exact counts of ambiguous and partial contracts.
For deliberately invalid programs they check the number of violated
implementation contracts. An unknown finding fails the regression run.
The third checks the Lean modules and compares seven operations on 45²
pairs of boundary values against Rust f64 arithmetic, including zero
signs. It also checks four rounding modes, abs, sign and two integer predicates on
the same values. The fourth also requires the pinned
reference binary at `target/typescript7/bin/tsc` from the project's
[reference setup](../docs/setup.md). Rebuild the binaries after changes.

[Primitive.lean](Primitive.lean) proves assignment is set inclusion for
arbitrary union and intersection trees in this fragment. It gives a separate
counterexample to transitivity with any. [Facts.lean](Facts.lean) reads
the [Rust TypeFacts constants](../crates/types/src/flags.rs) at elaboration.
The choice of rows and masks is manual. The proof checks both polarities
of every guard on every primitive and extends to compound guards.
[Check.lean](Check.lean) enumerates all 128 primitive subsets and predicts
130² direct assignments including any and unknown, 128² intersections,
both branches of 128 × 8 typeof guards and 128 × 14 further conditions
including compound tests, and 88² assignments between record types
with required properties. A second 88² matrix checks their intersections
in both directions for inhabited results. For empty intersections it checks
that assigning the first operand to the intersection fails. It also checks
64 unions against 16 discriminant
tests and 8 source records against 64 unions for each of the one-flag
and two-flag assignment checks.
The driver compares expected errors and
diagnostic text between both binaries. This is finite evidence for the
compiler builds on disk.
