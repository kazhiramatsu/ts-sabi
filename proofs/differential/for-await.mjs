import { runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Fixed scenarios exercise both the ordinary async iterator and the
// synchronous fallback. Numbers in the trace identify calls in ForAwaitTests.
const cases = [
  "native", "asyncError", "asyncBad", "iterBad", "iterError",
  "nextGetter", "nextBad", "nextError", "nextPrimitive", "nextReject", "nextPromise",
  "empty-valueError", "valueError", "doneError", "return", "return-absent",
  "return-nullReturn", "return-late", "return-returnGetter", "return-returnPromise",
  "return-returnBad", "return-returnError", "return-returnPrimitive", "return-returnReject",
  "return-valuePromise", "return-closeDone", "binding-returnError", "binding-returnReject",
  "break", "break-returnReject", "throw-returnGetter", "throw-returnError",
  "throw-returnPrimitive", "throw-returnReject", "throw-absent", "await",
  "nullAsync", "sync", "sync-noSync", "sync-nextError", "sync-nextPrimitive",
  "sync-empty-valueError", "sync-valueReject-returnError", "sync-valueReject-absent",
  "sync-empty-valueReject", "sync-return-valuePromise", "sync-return-absent",
  "sync-return-returnPrimitive", "sync-return-closeValueReject", "sync-throw-closeValueReject",
  "sync-break-closeDone", "sync-throw-returnGetter", "sync-await",
];

async function observe(name) {
  const flags = name.split("-");
  const has = flag => flags.includes(flag);
  let first = true, closed = false;
  const trace = [];
  function note(id, self, expected, args, arity = 0) {
    if (self !== expected || args.length !== arity) throw Error("Invalid iterator call " + id);
    trace.push(id);
  }
  function result(done, closing) {
    const obj = {
      get done() {
        note(25, this, obj, arguments);
        if ((closing && has("closeDone")) || has("doneError")) throw 25n;
        return done;
      },
      get value() {
        note(26, this, obj, arguments);
        if (has("valueError")) throw 26n;
        if (closing) return has("closeValueReject") ? Promise.reject(41n) : undefined;
        if (has("valueReject")) return Promise.reject(41n);
        return has("valuePromise") ? Promise.resolve(9n) : 7n;
      },
    };
    return obj;
  }
  const iterator = {
    get next() {
      note(23, this, iterator, arguments);
      if (has("nextGetter")) throw 23n;
      if (has("nextBad")) return undefined;
      return function () {
        note(24, this, iterator, arguments);
        const initial = first;
        if (initial) Object.defineProperty(this, "next", { value: undefined });
        first = false;
        if (has("nextError")) throw 24n;
        if (has("nextReject")) return Promise.reject(41n);
        if (has("nextPrimitive")) return undefined;
        const value = result(!initial || has("empty"), false);
        return initial && has("nextPromise") ? Promise.resolve(value) : value;
      };
    },
    get return() {
      note(27, this, iterator, arguments);
      if (has("returnGetter")) throw 27n;
      if (has("absent")) return undefined;
      if (has("nullReturn")) return null;
      if (has("returnBad")) return 0n;
      return function () {
        note(28, this, iterator, arguments);
        closed = true;
        if (has("returnError")) throw 28n;
        if (has("returnReject")) return Promise.reject(41n);
        if (has("returnPrimitive")) return 0n;
        const value = result(true, true);
        return has("returnPromise") ? Promise.resolve(value) : value;
      };
    },
    set bound(value) {
      note(29, this, iterator, arguments, 1);
      if (has("late")) {
        Object.defineProperty(this, "return", {
          get() { note(30, this, iterator, arguments); throw 30n; },
        });
      }
      if (has("binding")) throw 29n;
      this.current = typeof value === "bigint" ? value : 777n;
    },
  };
  function getIterator() {
    note(22, this, source, arguments);
    if (has("iterError")) throw 22n;
    return has("iterBad") ? undefined : iterator;
  }
  const source = {
    get [Symbol.asyncIterator]() {
      note(20, this, source, arguments);
      if (has("asyncError")) throw 20n;
      if (has("asyncBad")) return 3n;
      if (has("nullAsync")) return null;
      return has("sync") ? undefined : getIterator;
    },
    get [Symbol.iterator]() {
      note(21, this, source, arguments);
      return has("noSync") ? undefined : getIterator;
    },
  };
  async function run() {
    let sum = 0n;
    for await (iterator.bound of source) {
      const n = iterator.current;
      if (has("break")) { sum += n; break; }
      if (has("throw")) throw -7n;
      if (has("return")) return n + 1n;
      if (has("await")) return await n;
      sum += n;
    }
    return sum;
  }
  let active = true, ticks = 0;
  function finish(outcome) {
    active = false;
    return [name, outcome, trace.join(","), closed, ticks].join(" ");
  }
  const observed = run().then(
    v => finish("ok " + v),
    e => finish(e instanceof TypeError ? "TypeError" : "throw " + e),
  );
  queueMicrotask(function tick() {
    if (!active) return;
    if (++ticks > 10) throw Error("Unexpected iterator job count");
    queueMicrotask(tick);
  });
  return await observed;
}

// ECMA-262 (2025) §§27.1.6.2.1–2, 27.1.6.4 (2026 §§27.1.5.2.1–2, 27.1.5.4).
// Synchronous errors from IteratorNext and IteratorValue reject the
// adapter promise. They do not trigger IteratorClose. A throwing return
// getter also rejects that promise and its caller awaits the rejection.
// V8 in Node 25.2.1 produced the following four distinct observations.
// Match both entire rows so a model change or new divergence still fails.
const known = [
  ["sync-nextError", "throw 24 20,21,22,23,24 false 1", "throw 24 20,21,22,23,24,27,28 true 1"],
  ["sync-nextPrimitive", "TypeError 20,21,22,23,24 false 1", "TypeError 20,21,22,23,24,27,28 true 1"],
  ["sync-empty-valueError", "throw 26 20,21,22,23,24,25,26 false 1",
    "throw 26 20,21,22,23,24,25,26,27,28 true 1"],
  ["sync-throw-returnGetter", "throw -7 20,21,22,23,24,25,26,29,27 false 3",
    "throw -7 20,21,22,23,24,25,26,29,27 false 2"],
].map(([name, lean, node]) => ({ name, lean: name + " " + lean, node: name + " " + node }));
const modeled = runLean("ForAwaitCases.lean", cases);
if (modeled.length !== cases.length) throw Error("Unexpected number of Lean observations");
const actual = [];
for (const name of cases) actual.push(await observe(name));
const differences = cases.map((name, i) => ({ name, lean: modeled[i], node: actual[i] }))
  .filter(row => row.lean !== row.node);
const unexpected = differences.filter(row => !known.some(k =>
  k.name === row.name && k.lean === row.lean && k.node === row.node));
console.log(JSON.stringify({
  nodeVersion: process.version, total: cases.length, matched: cases.length - differences.length,
  differences, known, unexpected,
}));
if (unexpected.length) process.exitCode = 1;
