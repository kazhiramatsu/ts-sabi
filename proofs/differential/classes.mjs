import { mkdirSync, mkdtempSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Run with node proofs/differential/classes.mjs. Set LEAN_PATH to a
// checked build (e.g. "$PWD/target/lean") to reuse its dependencies.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// The only source compiled and executed is this fixed fixture. The three
// expected diagnostics cover illegal private operations at runtime.
const fixture = String.raw`
export const events: [string, object][] = [];
function mark(kind: string, receiver: object, value: bigint): bigint {
  events.push([kind, receiver]);
  return value;
}

export class Parent {
  #x = mark("base", this, 1n);
  static #y = 11n;
  static has(o: object): boolean { return #x in o; }
  static readY(): bigint { return this.#y; }
  readBase(): bigint { return this.#x; }
  get x(): object {
    events.push(["superGet", this]);
    return this;
  }
  set x(v: unknown) {
    if (typeof v !== "bigint") throw new TypeError();
    events.push(["superSet", this]);
    this.#x = v;
    events.push(["writeBase", this]);
  }
}

export class Child extends Parent {
  #x = mark("child", this, 2n);
  #m() {}
  get #get(): bigint {
    events.push(["privateGet", this]);
    return this.#x;
  }
  set #set(v: bigint) {
    events.push(["privateSet", this]);
    this.#x = v;
    events.push(["writeChild", this]);
  }
  static has(o: object): boolean { return #x in o; }
  read(): bigint { return this.#get; }
  write(v: bigint): void { this.#set = v; }
  readSuper(): object { return super.x; }
  writeSuper(v: bigint): void { super.x = v; }
  // @ts-expect-error A private method has no writable field slot.
  overwrite(): void { this.#m = 0n; }
  // @ts-expect-error A getter without a setter rejects the write.
  assignGetter(): void { this.#get = 0n; }
  // @ts-expect-error A setter without a getter rejects the read.
  readSetter(): bigint { return this.#set; }
}

export class Other {
  #z = mark("other", this, 3n);
  static has(o: object): boolean { return #z in o; }
}

export class NoParent extends null {}

export class Failing {
  static retained: Failing;
  #a = mark("base", this, 1n);
  #b = this.#fail();
  #c = mark("child", this, 2n);
  #fail(): bigint {
    Failing.retained = this;
    events.push(["init", this]);
    this.#a = 8n;
    events.push(["writeBase", this]);
    throw 99n;
  }
  static inspect(o: Failing) { return [#fail in o, o.#a, #b in o, #c in o]; }
}
`;

function attempt(body) {
  try {
    return body();
  } catch (error) {
    if (error instanceof TypeError) return "TypeError";
    if (typeof error === "bigint") return "throw:" + error + "n";
    throw error;
  }
}

async function runNode(temp) {
  const source = join(temp, "classes.ts");
  const typeRoots = join(temp, "empty");
  const entry = join(temp, "classes.mjs");
  mkdirSync(typeRoots);
  writeFileSync(source, fixture);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", temp, source]);
  renameSync(join(temp, "classes.js"), entry);
  const { Parent, Child, Other, NoParent, Failing, events } = await import(pathToFileURL(entry));
  const rows = [];
  function test(name, ...values) {
    const data = values.map(v => typeof v === "bigint" ? v + "n" : String(v));
    rows.push(name + " " + data.join(","));
  }
  function trace(receiver) {
    return events.splice(0).map(([name, seen]) => name + (seen === receiver ? "@self" : "@other"));
  }
  function descriptor(obj, key, target) {
    const d = Object.getOwnPropertyDescriptor(obj, key);
    return [d.value === target, d.writable, d.enumerable, d.configurable];
  }
  const c = new Child();
  test("chains", Object.getPrototypeOf(Child) === Parent,
    Object.getPrototypeOf(Child.prototype) === Parent.prototype,
    Object.getPrototypeOf(c) === Child.prototype);
  test("links", ...descriptor(Child, "prototype", Child.prototype),
    ...descriptor(Child.prototype, "constructor", Child));
  test("construct", ...trace(c));
  test("brands", Parent.has(c), Child.has(c), Reflect.ownKeys(c).length);
  test("fields", c.readBase(), c.read(), ...trace(c));
  test("static", Parent.readY(), attempt(() => Child.readY()));
  test("denied", attempt(() => c.overwrite()), attempt(() => c.assignGetter()),
    attempt(() => c.readSetter()), attempt(() => Parent.has(42n)));
  let traps = 0;
  const proxy = new Proxy(c, {
    get(...args) { traps++; return Reflect.get(...args); },
    set(...args) { traps++; return Reflect.set(...args); },
    has() { traps++; return true; },
  });
  for (const [label, obj] of [["prototype", Object.create(c)], ["proxy", proxy]]) {
    test(label, Parent.has(obj), Child.has(obj), attempt(() => Parent.prototype.readBase.call(obj)),
      attempt(() => Child.prototype.read.call(obj)), attempt(() => Child.prototype.write.call(obj, 7n)),
      ...trace(obj), traps);
  }
  Object.defineProperty(c, "x", { value: 0n, writable: true });
  test("superGet", c.x, c.readSuper() === c, ...trace(c));
  c.writeSuper(17n);
  test("superSet", c.readBase(), c.x, ...trace(c));
  Object.freeze(c);
  c.write(41n);
  test("frozen", c.readBase(), c.read(), ...trace(c));
  test("cycle", Reflect.setPrototypeOf(Parent.prototype, Child.prototype));
  Object.setPrototypeOf(Child, Other);
  const d = new Child();
  test("redirect", Object.getPrototypeOf(d) === Child.prototype, Parent.has(d),
    Child.has(d), Other.has(d), ...trace(d));
  test("null", Object.getPrototypeOf(NoParent) === Function.prototype,
    Object.getPrototypeOf(NoParent.prototype) === null, attempt(() => new NoParent()));
  const result = attempt(() => new Failing());
  test("partial", result, ...Failing.inspect(Failing.retained), ...trace(Failing.retained));
  return rows;
}

const temp = mkdtempSync(join(tmpdir(), "ts-verify-classes-"));
try {
  const actual = await runNode(temp);
  compare(actual, runLean("ClassCases.lean"), "class cases from the fixed tsc-rs fixture");
} finally {
  rmSync(temp, { recursive: true, force: true });
}
