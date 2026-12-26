import { compare, runLean } from "./runner.mjs";

// Only execute these fixed cases. Snapshots read descriptors on ordinary
// objects, so they do not invoke traps, getters or setters a second time.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const rows = [];
const symbols = [Symbol("same"), Symbol("same")];
const data = (value, writable = true, enumerable = true, configurable = true) =>
  ({ value, writable, enumerable, configurable });
const frozen = value => data(value, false, true, false);
const access = (get, set, enumerable = true, configurable = true) =>
  ({ get, set, enumerable, configurable });
const define = Object.defineProperty;

function world() {
  const refs = Array.from({ length: 20 }, () => Object.create(null));
  const calls = [];
  function val(x) {
    if (x === undefined) return "u";
    if (typeof x === "bigint") return x + "n";
    if (typeof x === "symbol" && symbols.includes(x)) return "s" + symbols.indexOf(x);
    if (x === 0) return Object.is(x, -0) ? "-0" : "+0";
    if (x === null || ["number", "string", "boolean"].includes(typeof x)) return String(x);
    if (refs.includes(x)) return "r" + refs.indexOf(x);
    throw Error("Unexpected identity.");
  }
  function fn(name, body) {
    return function (...args) {
      calls.push(name + "@" + val(this) + "(" + args.map(val).join(",") + ")");
      return body.apply(this, args);
    };
  }
  function snapshot(obj) {
    const props = Reflect.ownKeys(obj).map(key => {
      const d = Object.getOwnPropertyDescriptor(obj, key);
      const kind = Object.hasOwn(d, "value")
        ? val(d.value) + (d.writable ? "w" : "-")
        : (d.get ? "G" : "-") + (d.set ? "S" : "-");
      return val(key) + ":" + kind + (d.enumerable ? "e" : "-") + (d.configurable ? "c" : "-");
    });
    return val(Reflect.getPrototypeOf(obj)) + (Object.isExtensible(obj) ? "+" : "-") +
      "[" + props.join(",") + "]";
  }
  function test(label, watch, action, encode = val, observe = () => "") {
    let answer, result;
    try {
      answer = action();
    } catch (e) {
      if (e instanceof TypeError) result = "TypeError";
      else if (typeof e === "bigint") result = "throw:" + val(e);
      else throw e;
    }
    if (result === undefined) result = encode(answer);
    rows.push([label.join("/"), result, "[" + calls.join(",") + "]",
      ...watch.map(i => snapshot(refs[i]))].join(" ") + observe());
  }
  return { refs, fn, test, val };
}

function assignment(readMode, writeMode, sequence) {
  const { refs, fn, test } = world();
  const [, src, dst, proto, , last, , replacement] = refs;
  const target = sequence === "self" ? src : dst;
  define(replacement, "c", frozen(99n));
  src.a = 1n;
  define(src, "b", access(fn("read", () => {
    switch (readMode) {
      case "drop": delete src.c; break;
      case "hide": define(src, "c", { enumerable: false }); break;
      case "reveal": define(src, "c", { enumerable: true }); break;
      case "reinsert": delete src.c; src.d = 4n; src.c = 30n; break;
      case "replace": src.c = 30n; break;
      case "mutateThrow": src.d = 4n; throw -11n;
      case "reparent": Object.setPrototypeOf(target, replacement); break;
    }
    return 2n;
  }), undefined, readMode !== "hidden"));
  define(src, "c", data(3n, true, readMode !== "reveal"));
  define(dst, "a", data(-1n, writeMode !== "blockA"));
  if (writeMode.startsWith("parent")) Object.setPrototypeOf(dst, proto);
  const setter = fn("write", function (value) {
    this.m = value;
    if (writeMode === "setterThrow") throw -12n;
    if (writeMode === "lockSetter") Object.preventExtensions(target);
  });
  switch (writeMode) {
    case "hidden": define(dst, "b", data(6n, true, false, false)); break;
    case "writable": dst.b = 6n; break;
    case "readonly": define(dst, "b", frozen(6n)); break;
    case "noSetter": define(dst, "b", access()); break;
    case "setter":
    case "setterThrow":
    case "lockSetter": define(dst, "b", access(undefined, setter)); break;
    case "parentSetter": define(proto, "b", access(undefined, setter)); break;
    case "parentReadonly": define(proto, "b", frozen(6n)); break;
    case "parentWritable": proto.b = 6n; break;
    case "closed": Object.preventExtensions(dst); break;
    case "blockA":
    case "missing": break;
    default: throw Error(writeMode);
  }
  define(last, "z", access(fn("last", () => 5n)));
  const repeat = sequence === "repeat" ? [src] : [];
  test(["assign", readMode, writeMode, sequence], [1, 2, 3],
    () => Object.assign(target, undefined, src, null, ...repeat, last));
}

function order() {
  const names = [symbols[0], "10", "02", "0", "4294967295", "4294967294",
    symbols[1], "2", "1", "-0", "a", ""];
  for (const blocked of [undefined, ...names]) {
    const { refs, fn, test, val } = world();
    const [, src, dst] = refs;
    names.forEach((key, i) => define(src, key, access(fn("i" + i, () => BigInt(i)))));
    if (blocked !== undefined) define(dst, blocked, frozen(7n));
    test(["order", blocked === undefined ? "none" : val(blocked)], [2], () => Object.assign(dst, src));
  }
}

function sameValues(refs) {
  return [undefined, null, false, true, 0n, 8n, NaN, -0, 0, refs[8], refs[9], ...symbols, "x"];
}

function invariants(i, j, op) {
  const { refs, fn, test, val } = world();
  const [, target, , , handler] = refs;
  const values = sameValues(refs);
  const old = values[i], proposed = values[j];
  define(target, "b", frozen(old));
  handler.get = fn("get", () => proposed);
  handler.set = fn("set", () => op === "set" ? refs[8] : 0n);
  const proxy = refs[0] = new Proxy(target, handler);
  test([op, val(old), val(proposed)], [1], () => op === "get"
    ? Reflect.get(proxy, "b")
    : Reflect.set(proxy, "b", proposed));
}

function proxyCase(trap, property, op) {
  const { refs, fn, test } = world();
  const [, target, other, proto, handler, last] = refs;
  const getter = fn("read", () => 6n);
  const setter = fn("write", () => { if (property === "setterThrow") throw 82n; });
  const both = access(getter, setter, true, false);
  define(proto, "b", both);
  target.a = 1n;
  switch (property) {
    case "parent": Object.setPrototypeOf(target, proto); break;
    case "writable": target.b = 6n; break;
    case "hidden": define(target, "b", data(6n, true, false)); break;
    case "frozen": define(target, "b", frozen(6n)); break;
    case "empty": define(target, "b", access(undefined, undefined, true, false)); break;
    case "accessor":
    case "setterThrow": define(target, "b", both); break;
    case "getterOnly": define(target, "b", access(getter, undefined, true, false)); break;
    case "setterOnly": define(target, "b", access(undefined, setter, true, false)); break;
  }
  target.c = 3n;
  if (property === "nonextensible") Object.preventExtensions(target);
  if (op === "to") {
    other.a = 7n;
    other.b = 8n;
    other.c = 9n;
  }
  define(last, "z", access(fn("last", () => 5n)));
  const kind = ["get", "altGet", "from"].includes(op) ? "get" : "set";
  const invoke = fn(kind, (t, k, x) => {
    if (k !== "b") return kind === "get" ? Reflect.get(t, k, x) : Reflect.set(t, k, x);
    switch (trap) {
      case "trapThrow": target.a = 21n; throw 81n;
      case "freeze":
        if (Object.isExtensible(target) && Object.getOwnPropertyDescriptor(target, "b")?.configurable !== false) {
          define(target, "b", frozen(9n));
        }
        break;
      case "remove": delete target.c; break;
    }
    return trap === "falsy" ? 0n : 8n;
  });
  if (trap !== "forward") define(handler, kind, access(fn("lookup", () => {
    switch (trap) {
      case "null": return null;
      case "noncallable": return 1n;
      case "lookupThrow": throw 80n;
      case "lookupChange": target.a = 20n; return undefined;
      default: return invoke;
    }
  })));
  const { proxy, revoke } = Proxy.revocable(target, handler);
  refs[0] = proxy;
  if (trap === "revoked") revoke();
  const actions = {
    get: () => Reflect.get(proxy, "b"),
    altGet: () => Reflect.get(proxy, "b", other),
    altSet: () => Reflect.set(proxy, "b", 8n, other),
    primitiveSet: () => Reflect.set(proxy, "b", 8n, 42n),
    set: () => Reflect.set(proxy, "b", 8n),
    from: () => Object.assign(other, proxy, last),
    to: () => Object.assign(proxy, other, last),
  };
  test(["proxy", trap, property, op], [1, 2], actions[op]);
}

const [sym] = symbols;
const listings = [
  ["reorder", [sym, "b", "a"]], ["omitFixed", [sym, "a"]], ["omitLoose", ["b"]],
  ["extra", ["a", "b", sym, "c"]], ["duplicate", ["a", "b", sym, "a"]],
  ["symbolDuplicate", [sym, sym, "a", "b"]], ["invalid", ["a", 3n, sym]],
  ["invalidThrow", [{}, undefined]], ["throw", ["b", undefined]],
  ["duplicateThrow", ["a", "a", undefined]], ["empty", []],
];

function listing(mode, closed, hidden, name, items, assign) {
  const { refs, fn, test, val } = world();
  const [, target, other, , handler, , array] = refs;
  target.a = 1n;
  define(target, "b", frozen(2n));
  define(target, sym, data(3n, true, !hidden));
  if (closed) Object.preventExtensions(target);
  handler.get = fn("get", Reflect.get);
  if (mode !== "forward") handler.ownKeys = fn("own", () => {
    if (mode === "trapThrow") throw 91n;
    return mode === "badResult" ? 4n : array;
  });
  define(array, "length", access(fn("length", () => {
    switch (mode) {
      case "lengthThrow": throw 92n;
      case "lengthBig": return 2n;
      case "lengthSymbol": return symbols[1];
      case "fraction": return 2.5;
      case "nan": return NaN;
      default: return items.length;
    }
  })));
  items.forEach((item, i) => define(array, i, access(fn("i" + i, () => {
    if (!i) {
      if (mode === "close") Object.preventExtensions(target);
      if (mode === "remove") delete target.a;
      if (mode === "freeze") define(target, "a", frozen(1n));
    }
    if (item === undefined) throw 93n;
    return item;
  }))));
  const { proxy, revoke } = Proxy.revocable(target, handler);
  refs[0] = proxy;
  if (mode === "revoked") revoke();
  const labels = [mode, closed, hidden, name];
  if (assign) test(["copyKeys", ...labels], [1, 2], () => Object.assign(other, proxy));
  else test(["ownKeys", ...labels], [1, 2], () => Reflect.ownKeys(proxy), keys => keys.map(val).join(","));
}

function prototype(initial, locked, kind, depth, strict) {
  const { refs, test, val } = world();
  const obj = refs[1], old = initial ? refs[3] : null, tip = refs[4 + depth];
  refs[3].a = 3n;
  Object.setPrototypeOf(obj, old);
  if (locked) Object.preventExtensions(obj);
  for (let i = 4; i < 4 + depth; i++) Object.setPrototypeOf(refs[i], refs[i + 1]);
  if (kind === "cycle") Object.setPrototypeOf(tip, obj);
  else tip.a = 4n;
  const proposed = { clear: null, same: old, self: obj, chain: refs[4], cycle: refs[4] }[kind];
  const change = strict ? Object.setPrototypeOf : Reflect.setPrototypeOf;
  const before = val(obj.a);
  test(["prototype", initial, locked, kind, depth, strict], [1], () => change(obj, proposed), val, () => {
    const after = val(obj.a);
    refs[3].a = 30n;
    tip.a = 40n;
    return " " + [before, after, val(obj.a)].join(",");
  });
}

for (const readMode of ["plain", "hidden", "drop", "hide", "reveal", "reinsert", "replace",
  "mutateThrow", "reparent"]) {
  for (const writeMode of ["missing", "hidden", "writable", "readonly", "noSetter", "setter",
    "setterThrow", "lockSetter", "parentSetter", "parentReadonly", "parentWritable", "closed", "blockA"]) {
    for (const sequence of ["once", "repeat"]) assignment(readMode, writeMode, sequence);
  }
  assignment(readMode, "missing", "self");
}
order();

const indices = [...sameValues(world().refs).keys()];
for (const i of indices) {
  for (const j of indices) {
    for (const op of ["get", "set", "false"]) invariants(i, j, op);
  }
}
for (const trap of ["forward", "null", "noncallable", "lookupThrow", "lookupChange", "success",
  "falsy", "trapThrow", "freeze", "remove", "revoked"]) {
  for (const property of ["absent", "writable", "hidden", "frozen", "empty", "accessor",
    "getterOnly", "setterOnly", "parent", "setterThrow", "nonextensible"]) {
    for (const op of ["get", "set", "altGet", "altSet", "primitiveSet", "from", "to"]) proxyCase(trap, property, op);
  }
}

for (const mode of ["normal", "close", "remove", "freeze", "fraction", "nan", "lengthBig",
  "lengthSymbol", "lengthThrow", "trapThrow", "badResult", "forward", "revoked"]) {
  const variants = ["normal", "close", "remove", "freeze", "fraction"].includes(mode)
    ? listings : listings.slice(0, 1);
  for (const closed of [false, true]) {
    for (const hidden of [false, true]) {
      for (const [name, items] of variants) {
        listing(mode, closed, hidden, name, items, false);
        listing(mode, closed, hidden, name, items, true);
      }
    }
  }
}

for (const initial of [false, true]) {
  for (const locked of [false, true]) {
    for (const kind of ["clear", "same", "self", "chain", "cycle"]) {
      const count = ["chain", "cycle"].includes(kind) ? 7 : 1;
      for (let depth = 0; depth < count; depth++) {
        for (const strict of [false, true]) prototype(initial, locked, kind, depth, strict);
      }
    }
  }
}

compare(rows, runLean("ObjectCases.lean"), "object cases");
