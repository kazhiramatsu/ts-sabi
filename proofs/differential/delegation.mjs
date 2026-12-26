import { compare, runLean } from "./runner.mjs";

// Fixed synchronous generator bodies only. String labels describe
// iterator method configurations and caller request sequences.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");

function* basic(source) {
  const value = yield* source;
  yield value;
  return 77n;
}
function* recover(source) {
  try {
    const value = yield* source;
    yield value;
    return 77n;
  } catch (error) {
    return error instanceof TypeError ? -5n : error;
  }
}
function* cleanup(source) {
  try {
    const value = yield* source;
    yield value;
    return 77n;
  } finally {
    yield 88n;
  }
}

function value(x) {
  if (x === undefined) return "_";
  if (typeof x === "bigint") return String(x);
  throw Error("Unexpected value.");
}
function abrupt(e) {
  if (e instanceof TypeError) return "TypeError";
  if (typeof e === "bigint") return "!" + e;
  throw e;
}

function fixture(cfg) {
  const events = [], ids = new Map(), results = new Map();
  const source = {}, iterator = {}, target = {}, marker = {};
  function changed(id) {
    Object.setPrototypeOf(target, marker);
    events.push("*");
    throw BigInt(id);
  }
  function result(id) {
    if (!results.has(id)) {
      const obj = {
        get done() {
          if (this !== obj) throw Error("Incorrect done receiver.");
          events.push("d" + id);
          if (id === 23) changed(35);
          return id < 20 ? 0n : 1n;
        },
        get value() {
          if (this !== obj) throw Error("Incorrect value receiver.");
          events.push("v" + id);
          if (id < 20 || id === 24) changed(36);
          return BigInt(id + 100);
        },
      };
      ids.set(obj, id);
      results.set(id, obj);
    }
    return results.get(id);
  }
  function install(obj, key, mode, tag, getter, success) {
    if (mode === "absent") return;
    Object.defineProperty(obj, key, {
      configurable: true,
      get() {
        if (this !== obj) throw Error("Incorrect getter receiver.");
        events.push("g" + tag);
        if (mode === "nullish") return null;
        if (mode === "noncallable") return {};
        if (mode === "getterError") changed(getter);
        return function (...args) {
          if (this !== obj) throw Error("Incorrect method receiver.");
          events.push(tag.toLowerCase() + "(" + args.map(value).join(",") + ")");
          if (mode === "methodError") changed(getter + 10);
          if (mode === "primitive") return 0n;
          if (mode === "unfinished") return result(11);
          if (mode === "doneError") return result(23);
          if (mode === "valueError") return result(24);
          if (mode === "finished") return result(20);
          return success(...args);
        };
      },
    });
  }
  install(source, Symbol.iterator, cfg.iterator, "I", 31, () => iterator);
  install(iterator, "next", cfg.next, "N", 32, x => result(x === undefined ? 10 : 20));
  install(iterator, "return", cfg.returning, "R", 33, () => result(21));
  install(iterator, "throw", cfg.throwing, "T", 34, () => result(22));
  function ask(g, kind) {
    let out;
    try {
      out = kind === "N" ? g.next(7n) : kind === "R" ? g.return(8n) : g.throw(9n);
    } catch (e) {
      return abrupt(e);
    }
    // Never read a shared value getter on behalf of the outer generator.
    if (ids.has(out)) return "s" + ids.get(out);
    if (typeof out.done !== "boolean" || !Object.hasOwn(out, "value")) {
      throw Error("Invalid outer iterator result.");
    }
    return (out.done ? "=" : "+") + value(out.value);
  }
  function effects() {
    return events.join(",") + (Object.getPrototypeOf(target) === marker ? " changed" : " clean");
  }
  return { source, iterator, ask, effects };
}

const modes = ["regular", "absent", "nullish", "noncallable", "getterError",
  "methodError", "primitive", "unfinished", "doneError", "valueError", "finished"];
const configs = [
  {},
  ...modes.slice(1, 7).map(iterator => ({ iterator })),
  ...modes.slice(1).map(next => ({ next })),
  ...modes.slice(1).map(returning => ({ returning })),
  ...modes.slice(1).map(throwing => ({ throwing })),
  ...modes.slice(1).map(returning => ({ throwing: "absent", returning })),
  { throwing: "nullish", returning: "methodError" },
  { throwing: "noncallable", returning: "methodError" },
];

function sequences(length) {
  if (!length) return [""];
  return sequences(length - 1).flatMap(pre => ["N", "R", "T"].map(kind => pre + kind));
}

const all = sequences(4);
const opened = sequences(3).map(tail => "N" + tail);
const rows = [];
for (const [index, cfg] of configs.entries()) {
  for (const [label, body, inputs] of [
    ["basic", basic, all], ["catch", recover, opened], ["finally", cleanup, opened],
  ]) {
    for (const seq of inputs) {
      const { source, ask, effects } = fixture(cfg);
      const stream = body(source);
      const replies = [...seq].map(kind => ask(stream, kind));
      rows.push(label + "/" + index + "/" + seq + " " + replies.join(",") + " " + effects());
    }
  }
}

// A direct for-of exit invokes IteratorClose. Supply unobserved setup
// operations so the compared trace begins at the return-method lookup.
function stop(source, throwing) {
  for (const item of source) {
    if (throwing) throw 9n;
    return item;
  }
  throw Error("Expected one iteration.");
}
for (const [index, returning] of modes.entries()) {
  for (const throwing of [false, true]) {
    const { iterator, effects } = fixture({ returning });
    delete iterator.next;
    iterator.next = () => ({ done: false, value: 8n });
    const source = { [Symbol.iterator]() { return iterator; } };
    let outcome;
    try {
      outcome = "=" + value(stop(source, throwing));
    } catch (e) {
      outcome = abrupt(e);
    }
    rows.push("close/" + index + (throwing ? "/throw " : "/return ") + outcome + " " + effects());
  }
}
for (const kind of "NRT") {
  const { source, iterator, ask } = fixture({});
  const g = basic(source);
  if (ask(g, "N") !== "s10") throw Error("Expected delegation.");
  delete iterator.next;
  delete iterator.return;
  delete iterator.throw;
  rows.push("delete/" + kind + " " + ask(g, kind));
}

compare(rows, runLean("DelegationCases.lean"), "generator delegation and iterator close cases");
