import { runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const cases = [
  "symbol-first", "symbol-first-throw", "symbol-first-delete", "symbol-first-both-throw",
  "string-first", "symbol-first-created-null", "symbol-first-index", "symbol-first-hidden",
  "symbol-first-assign",
];

// Ordinary accessor properties, no proxies. For symbol-first the object
// literal and spread below suffice to reproduce the getter order.
function observe(name) {
  const s = Symbol("s");
  const calls = [];
  let source = {
    get [s]() {
      if (this !== source) throw Error("Wrong symbol receiver.");
      calls.push("s");
      if (name === "symbol-first-throw" || name === "symbol-first-both-throw") throw 7n;
      if (name === "symbol-first-delete") delete this.x;
      return 2n;
    },
    get x() {
      if (this !== source) throw Error("Wrong string receiver.");
      calls.push("x");
      if (name === "symbol-first-both-throw") throw 8n;
      return 1n;
    },
  };
  if (name === "symbol-first-created-null" || name === "string-first") {
    const alternative = name === "string-first" ? {} : Object.create(null);
    const order = name === "string-first" ? ["x", s] : [s, "x"];
    for (const key of order) {
      Object.defineProperty(alternative, key, Object.getOwnPropertyDescriptor(source, key));
    }
    source = alternative;
  }
  if (name === "symbol-first-index") {
    Object.defineProperty(source, "2", {
      enumerable: true, configurable: true,
      get() {
        if (this !== source) throw Error("Wrong index receiver.");
        calls.push("i");
        return 3n;
      },
    });
  }
  if (name === "symbol-first-hidden") Object.defineProperty(source, s, { enumerable: false });
  const keyName = key => key === s ? "s" : key === "2" ? "i" : key;
  const keys = () => Reflect.ownKeys(source).map(keyName).join(",");
  if (keys() !== (name === "symbol-first-index" ? "i,x,s" : "x,s")) {
    throw Error("Unexpected input own key order.");
  }

  let result;
  try {
    const copy = name === "symbol-first-assign" ? Object.assign({}, source) : { ...source };
    result = "ok " + Reflect.ownKeys(copy).map(key => {
      const d = Object.getOwnPropertyDescriptor(copy, key);
      if (!d.enumerable || !d.writable || !d.configurable || typeof d.value !== "bigint") {
        throw Error("Unexpected copy descriptor.");
      }
      return keyName(key) + "=" + d.value;
    }).join(",");
  } catch (e) {
    if (typeof e !== "bigint") throw e;
    result = "throw " + e;
  }
  return [name, result, calls.join(","), keys()].join(" ");
}

// ECMA-262 (2025) 7.3.25 and 10.1.11.1. The two orders are observable
// even when all keys copied are identical. The final two columns are
// getter calls and remaining source keys. Exact Node v25.2.1 observations
// are identified here. Other differences fail, and fixes count as matches.
const known = [
  ["symbol-first", "ok x=1,s=2 x,s x,s", "ok x=1,s=2 s,x x,s"],
  ["symbol-first-throw", "throw 7 x,s x,s", "throw 7 s x,s"],
  ["symbol-first-delete", "ok x=1,s=2 x,s s", "ok s=2 s s"],
  ["symbol-first-both-throw", "throw 8 x x,s", "throw 7 s x,s"],
].map(([name, lean, node]) => ({ name, lean: name + " " + lean, node: name + " " + node }));
const modeled = runLean("SpreadOrderCases.lean", cases);
if (modeled.length !== cases.length) throw Error("Unexpected number of Lean observations");
const actual = cases.map(observe);
const differences = cases.map((name, i) => ({ name, lean: modeled[i], node: actual[i] }))
  .filter(row => row.lean !== row.node);
const unexpected = differences.filter(row => !known.some(k =>
  k.name === row.name && k.lean === row.lean && k.node === row.node));
console.log(JSON.stringify({
  nodeVersion: process.version, total: cases.length, matched: cases.length - differences.length,
  differences, known, unexpected,
}));
if (unexpected.length) process.exitCode = 1;
