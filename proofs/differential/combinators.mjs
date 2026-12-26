import { compare, runLean } from "./runner.mjs";

// Fixed finite iterables only. Sample pending results with a second race
// participant so these checks do not depend on timers or timeouts.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const pending = Symbol("pending");

function deferred() {
  let resolve, reject;
  const promise = new Promise((ok, fail) => { resolve = ok; reject = fail; });
  return { promise, resolve, reject };
}

function element(value) {
  if (typeof value === "bigint") return value + "n";
  if (value === undefined) return "undefined";
  if (Object.getPrototypeOf(value) !== Object.prototype) throw Error("Unexpected snapshot prototype");
  const key = value.status === "fulfilled" ? "value" : "reason";
  if (Reflect.ownKeys(value).join() !== "status," + key) throw Error("Unexpected snapshot keys");
  return value.status + ":" + element(value[key]);
}

function encode(value) {
  if (value === pending) return "pending";
  if (!Array.isArray(value)) return element(value);
  const d = Object.getOwnPropertyDescriptor(value, "length");
  const keys = Array.from(value.keys()).concat("length");
  if (!d.writable || d.enumerable || d.configurable || Object.getPrototypeOf(value) !== Array.prototype ||
      Reflect.ownKeys(value).join() !== keys.join()) throw Error("Unexpected result array");
  return "[" + value.map(element).join() + "]";
}

function rejection(error) {
  if (!(error instanceof AggregateError)) return "reject:" + element(error);
  const d = Object.getOwnPropertyDescriptor(error, "errors");
  if (!d.writable || d.enumerable || !d.configurable) throw Error("Unexpected errors descriptor");
  return "AggregateError" + encode(d.value);
}

const rows = [];
async function sample(name, result) {
  const value = await Promise.race([result, pending]).then(encode, rejection);
  rows.push(name + " " + value);
}

await sample("emptyAll", Promise.all([]));
await sample("emptyAllSettled", Promise.allSettled([]));
await sample("emptyAny", Promise.any([]));
await sample("emptyRace", Promise.race([]));
const ordinary = Promise.all([undefined]);
await sample("ordinaryNow", ordinary);
await sample("ordinaryLater", ordinary);

async function reversed(name, kind, second, first) {
  const a = deferred(), b = deferred();
  const result = Promise[kind]([a.promise, b.promise]);
  b[second](2n);
  await 0;
  if (first) {
    a[first](1n);
    await 0;
  }
  await sample(name, result);
}

await reversed("allWait", "all", "resolve");
await reversed("allEarly", "all", "reject");
await reversed("anyWait", "any", "reject");
await reversed("anyEarly", "any", "resolve");
await reversed("settledWait", "allSettled", "reject");
await reversed("allOrder", "all", "resolve", "resolve");
await reversed("snapshots", "allSettled", "reject", "resolve");
await reversed("errors", "any", "reject", "reject");
await reversed("raceFirst", "race", "resolve", "reject");
await reversed("raceRejected", "race", "reject", "resolve");
await reversed("allFirst", "all", "reject", "reject");
await reversed("anyFirst", "any", "resolve", "resolve");

const shared = deferred();
const repeated = Promise.all([shared.promise, 9n, shared.promise]);
shared.resolve(4n);
await 0;
await sample("repeat", repeated);

const hostile = {
  then(resolve, reject) {
    resolve(7n);
    resolve(8n);
    reject(9n);
    throw undefined;
  },
};
for (const [name, kind] of [["hostileAll", "all"], ["hostileRace", "race"], ["hostileAny", "any"]]) {
  const result = Promise[kind]([hostile, 3n]);
  await 0;
  await 0;
  await sample(name, result);
}

compare(rows, runLean("PromiseCombinatorCases.lean"), "fixed Promise combinator cases");
