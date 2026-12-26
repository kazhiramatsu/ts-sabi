# Unicode regular expressions inside a surrogate pair

Run the standalone reproductions with Node or Deno. On macOS, the
same scripts also run in JavaScriptCore via JavaScript for Automation.

```sh
node proofs/differential/regexp-surrogate.js
node proofs/differential/regexp-lookahead.js
deno run proofs/differential/regexp-surrogate.js
deno run proofs/differential/regexp-lookahead.js
osascript -l JavaScript proofs/differential/regexp-surrogate.js
osascript -l JavaScript proofs/differential/regexp-lookahead.js
target/release/ts-verify --harness --node --case regexp-boundary --json
```

The results below were collected on macOS 26.5.1 (25F80), with
JavaScriptCore 21624.2.5.11.4, Node v25.2.1 (V8 14.1.146.11-node.14)
and Deno 2.6.3 (V8 14.2.231.17-rusty). No iOS runtime was available.
To record the corresponding versions for a new run, use the commands
below.

```sh
sw_vers
defaults read /System/Library/Frameworks/JavaScriptCore.framework/Resources/Info.plist CFBundleVersion
node -p "process.versions.v8"
deno eval "console.log(Deno.version.v8)"
```

## Non-word boundary

The [first reproduction](regexp-surrogate.js) tests a non-word boundary.
For `"0\u{10000}0"`, the UTF-16 code units are `0030 D800 DC00 0030`.
In Unicode mode the candidate offsets for a search starting at zero are
0, 1, 3 and 4. At each, exactly one side is a word character. The
non-boundary assertion `\B` therefore fails. Without `u`, position 2
is also a candidate and both sides there are non-word code units.
See ECMA-262 (2025)
[RegExpBuiltinExec](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-regexpbuiltinexec)
and [AdvanceStringIndex](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-advancestringindex).

| Engine | `/\B/u` index | `/\B/` index | `/\B/u.test` | `/\B/.test` |
| --- | --- | --- | --- | --- |
| JavaScriptCore 21624 | no match | 2 | false | true |
| Node v25.2.1 | 2 | 2 | true | true |
| Deno 2.6.3 | 2 | 2 | true | true |

## Negative lookahead at the end of input

The [second reproduction](regexp-lookahead.js) tests `/(?!.)/gsu` on the
single code point U+10000. With `s`, the dot matches that character at
offset 0, so its negative assertion fails there. With `u`,
[AdvanceStringIndex](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-advancestringindex)
then advances by two UTF-16 units. The assertion succeeds at the end,
where [GetStringIndex](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-getstringindex)
maps character position 1 to code-unit offset 2. The empty match starts
and ends there.

| Model or engine | Match index | Written `lastIndex` |
| --- | --- | --- |
| ECMA-262 (2025), Lean | 2 | 2 |
| JavaScriptCore 21624 | 1 | 1 |
| Node v25.2.1 | 1 | 1 |
| Deno 2.6.3 | 1 | 1 |

[The Lean proof](../RegExpIndexRuntime.lean) shows that the matcher
writes the input length for **every** string starting at index zero.
[The source test](../RegExpIndexAheadTests.lean) connects this theorem to
the independent TypeScript and JavaScript readers for
[`endAhead.ts`](../regex/endAhead.ts). Its inclusive bounds hold in both
observations, so checking only the bounds would miss this discrepancy.

## Recorded cases

The [suite](regexp-boundary.mjs) compares Lean and Node on 12 strings
for each of four modules. On Node v25.2.1, 32 of 48 rows agree. The
remaining 16 consist of three plain searches (`check`), eight sticky
searches (`sticky` and `multi`) and five negative lookaheads (`ahead`).
Each known difference pins the input label and both observations.
The test accepts agreement if an engine changes. Any new difference
fails, and `--strict` requires equality for all rows.
