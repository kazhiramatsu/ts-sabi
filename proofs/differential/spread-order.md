# Getter order in object spread

Run these commands from the repository root after building the verifier.

```sh
target/release/ts-verify --harness --node --case spread-order --json
target/release/ts-verify --harness --node --case spread-order --strict --json
node proofs/differential/spread-order.mjs
```

The [Lean probes](SpreadOrderCases.lean) run [the object model](../ObjectCollections.lean) with accessor hooks. The [JavaScript probes](spread-order.mjs) evaluate object literals and record calls, completion, copy descriptors and the remaining source keys. These examples exercise effects outside the all-input guarantee for data-only copies in `--collection-spec`.

A minimal example that changes the exception is

```js
const s = Symbol("s");
const source = {
  get [s]() { throw 7n; },
  get x() { throw 8n; }
};
try {
  const copy = { ...source };
} catch (value) {
  console.log(value);
}
```

[Object literal spread](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-runtime-semantics-propertydefinitionevaluation) uses [CopyDataProperties](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-copydataproperties). The operation takes a snapshot of the source keys, rechecks each descriptor and reads the enumerable values in that order. The [ordinary object order](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinaryownpropertykeys) starts with array indices, followed by other string keys and then symbols. This puts `x` before `s` even when `s` was created first.

On this checkout, Node v25.2.1 (V8 14.1.146.11-node.14) matched five probes and produced four distinct differences.

| Probe | Lean | Node |
| --- | --- | --- |
| Symbol created first | Calls x, s | Calls s, x. Same copied properties |
| Symbol getter throws | Calls x, s and throws 7n | Calls s and throws 7n |
| Symbol getter deletes x | Copies x and s | Copies only s |
| Both getters throw | Throws 8n from x | Throws 7n from s |

The five matching controls create the string first, use `Object.create(null)`, include index 2, hide the symbol, or copy with `Object.assign`. The harness accepts a known difference only when both complete observations match the recorded pair. An engine fix increases the match count. The strict run fails on any remaining difference. Other engine versions may behave differently.
