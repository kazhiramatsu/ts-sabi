import { compare, runLean } from "./runner.mjs";

// Execute only these fixed cases. Pass LEAN_PATH to reuse a checked build.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");

function pending() {
  let resolve, reject;
  const promise = new Promise((ok, fail) => { resolve = ok; reject = fail; });
  return { promise, resolve, reject };
}

function observe(promise) {
  return promise.then(
    value => typeof value === "object" ? "object" : "+" + value,
    error => error instanceof TypeError ? "TypeError" : "-" + error,
  );
}

function inspectThen(proto) {
  return new Promise((resolve, reject) => {
    resolve(Object.create(proto));
    reject(new TypeError());
  });
}

function following() {
  const source = pending();
  const target = new Promise((resolve, reject) => {
    resolve(source.promise);
    reject(8n);
  });
  return { source, target };
}

const rows = [];
function test(name, ...observed) {
  rows.push(name + " " + observed.join(" "));
}

test("resolve", await observe(new Promise((resolve, reject) => {
  resolve(3n);
  reject(8n);
  throw new TypeError();
})));
test("reject", await observe(new Promise((resolve, reject) => {
  reject(8n);
  resolve(3n);
  throw new TypeError();
})));
test("executor", await observe(new Promise(() => { throw 8n; })));
const self = pending();
self.resolve(self.promise);
test("self", await observe(self.promise));

const fifo = pending(), order = [];
for (const tag of [6, 2]) fifo.promise.catch(e => order.push(tag + "-" + e));
fifo.reject(8n);
fifo.promise.catch(e => order.push("5-" + e));
await 0;
test("fifo", order.join(","));

const a = following();
await 0;
a.source.resolve(4n);
test("adoptPending", await observe(a.target));
const b = following();
b.source.reject(8n);
test("adoptRejected", await observe(b.target));
const x = pending(), y = pending();
x.resolve(y.promise);
y.resolve(x.promise);
await 0;
test("cycle", await Promise.race([x.promise, "pending"]), await Promise.race([y.promise, "pending"]));
test("noncallable", await observe(inspectThen({ then: {} })));

let target = {};
const marker = {};
function effectAndThrow() {
  Object.setPrototypeOf(target, marker);
  throw 8n;
}
function effect() {
  return Object.getPrototypeOf(target) === marker ? "effect" : "clean";
}
const getterFailed = inspectThen({ get then() { return effectAndThrow(); } });
test("throwingGetter", await observe(getterFailed), effect());

const events = [];
const proto = {
  get then() {
    events.push(this === receiver ? "get" : "wrong receiver");
    return function (resolve, reject) {
      events.push(this === receiver ? "call" : "wrong receiver");
      resolve(7n);
      reject(8n);
      throw new TypeError();
    };
  },
};
const receiver = Object.create(proto);
const captured = new Promise((resolve, reject) => {
  resolve(receiver);
  reject(new TypeError());
});
test("lookup", events.join(","));
delete proto.then;
const result = await observe(captured);
test("dispatch", events.join(","), result);
test("throwingThen", await observe(inspectThen({ then() { throw 8n; } })));
test("borrowedThen", await observe(inspectThen({ then: Promise.prototype.then })));

target = {};
const thrown = Promise.resolve(0n).then(effectAndThrow);
const forwarded = thrown.then(undefined, true);
const recovered = forwarded.catch(() => 6n);
test("handlers", await observe(thrown), await observe(forwarded), await observe(recovered), effect());
const handlerCycle = Promise.resolve().then(() => handlerCycle);
test("handlerCycle", await observe(handlerCycle));

const later = {}, value = Object.create(later);
const source = Promise.resolve(value);
const adopted = new Promise(resolve => resolve(source));
later.then = function (resolve, reject) {
  resolve(7n);
  reject(8n);
  throw new TypeError();
};
test("changedValue", await observe(adopted));

compare(rows, runLean("PromiseCases.lean"), "fixed promise cases");
