# Checking async iterator cleanup

Run `node proofs/differential/for-await.mjs` from the repository root. With
`LEAN_PATH` unset the runner builds the imported Lean modules in a temporary
directory. It compares 53 fixed executions with Node. The output is one
JSON object. `total` and `matched` count executions and exact matches.
`differences` lists actual mismatches, `known` lists recorded pairs, and
`unexpected` contains any mismatches outside that list. The process fails
on any unexpected pair. A fixed engine that agrees with Lean counts as a
match. The last two fields in each observation record whether the
`return` call changed the heap and the number of FIFO checkpoints before
completion. Calls 27 and 28 denote the getter and the call of `return`.

The [2025 async-from-sync rules](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-async-from-sync-iterator-objects)
are implemented in `ForAwait.Adapter`. Sections 27.1.6.2.1–2 and 27.1.6.4
became 27.1.5.2.1–2 and 27.1.5.4 in [2026](https://tc39.es/ecma262/2026/multipage/control-abstraction-objects.html#sec-async-from-sync-iterator-objects).
The following observations are specific to the installed engines.

| Case | Lean and local JavaScriptCore | Node v25.2.1 |
| --- | --- | --- |
| `sync-nextError` | Reject after throwing `next` | Also get and call `return` |
| `sync-nextPrimitive` | Reject with TypeError | Also get and call `return` |
| `sync-empty-valueError` | Reject after throwing `value` getter | Also get and call `return` |
| `sync-throw-returnGetter` | Three FIFO checkpoints | Two FIFO checkpoints |

The first three failures occur before adapting the yielded value. The
last case has a throwing `return` getter. The adapter must reject its
promise and the caller must await it. The original body throw takes
precedence in both engines.

## Rejection of a yielded promise

Run the same six isolated cases with `node proofs/differential/rejected-yield.js`
and, where available, `jsc proofs/differential/rejected-yield.js`. On this Mac
the shell is `/System/Library/Frameworks/JavaScriptCore.framework/Versions/A/Helpers/jsc`.
Each timer prints the current observations as JSON. The delays are timer
arguments, not guaranteed elapsed times.

For a rejected yield from an open iterator, §27.1.6.4 calls
[IteratorClose](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-iteratorclose).
Its step 5 preserves the original throw even if getting or calling `return`
fails. A completed iterator skips the close. Node v25.2.1 and Lean keep
the original rejection 41 in every case. The local JavaScriptCore shell
reported a pending result at all three checkpoints for `callThrows`,
rejection 27 for `getterThrows`, and a call to `return` for `done`. Waiting
for one pending case before starting the others can hide later results.
The isolated probe starts each case independently. A pending observation
does not establish nontermination.
