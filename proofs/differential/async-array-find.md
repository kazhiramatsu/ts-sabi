# Checking early exits from a for-await search

Run `node proofs/differential/async-array-find.mjs` from the repository root.
The runner compiles three fixed TypeScript modules and reads each pair of
TypeScript and emitted JavaScript files in Lean. With `LEAN_PATH` unset,
it builds the imported Lean modules in a temporary directory.

Each program runs on ordinary dense bigint arrays and then on copies
whose iterators delegate to the built-in array iterator. The source
contract assumes the ordinary arrays are stable. Separate tests of
eleven close behaviors use the instrumented copies. For each ordinary
array, settlement and the contract result must agree with the copy
having no `return` method. The 528 compared rows record the originally
selected value or rejection, postcondition verdict where applicable,
FIFO turns, and call order at each checkpoint.

| Symbol | Observation |
| --- | --- |
| P, S | Returned promise pending or settled |
| A, N | Acquire iterator or invoke next |
| G, R | Get or invoke return |
| D, V | Get done or value on the close result |

The JSON fields `total`, `matched`, `differences`, `known` and `unexpected`
follow [the iterator comparison format](for-await.md). Every mismatch
must match both full observations for its recorded input. A corrected
engine may agree with Lean. Unrecognized differences fail the run.

## Throw from the return getter

On Node v25.2.1, 504 rows matched. For 24 inputs where a getter for
`return` threw during early exit, Node rejected the outer promise one
FIFO turn earlier. The reason was the same. These runs extend the
`sync-throw-returnGetter` observation to both break and return.

The [ECMA-262 2025 async-from-sync adapter](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-async-from-sync-iterator-objects)
in §27.1.6.2.2 rejects its own promise on an abrupt GetMethod.
[AsyncIteratorClose §7.4.13](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-asynciteratorclose)
then awaits that promise. The same operations appear in
[the current adapter algorithm](https://tc39.es/ecma262/multipage/control-abstraction-objects.html#sec-async-from-sync-iterator-objects)
and [the current close algorithm](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-asynciteratorclose).

Run the isolated checks with `node proofs/differential/array-find-close.js`
and `jsc proofs/differential/array-find-close.js`. Each counts FIFO markers
at entry to the catch handler. The local JavaScriptCore shell is
`/System/Library/Frameworks/JavaScriptCore.framework/Versions/A/Helpers/jsc`.

| Failure on the first match | Lean | JavaScriptCore | Node v25.2.1 |
| --- | --- | --- | --- |
| Getter throws, break or return | 3 | 3 | 2 |
| Method throws, break or return | 3 | 3 | 3 |
