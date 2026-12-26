import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these fixed programs are compiled and executed.
const factory = `function make(base: bigint): (this: bigint, a: bigint, b: bigint) => bigint {
    let total = base;
    return function (this: bigint, a: bigint, b: bigint): bigint {
        total += a;
        return this + total + b;
    };
}
export function use(x: bigint): bigint {
    const add = make(x);
    const left = add.bind(2n, 3n);
    const first = left.call(5n, 4n);
    const second = add.apply(7n, [8n, 9n]);
    return first + second;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 36n;
}`;
const lexical = `function make(this: bigint, x: bigint): (y: bigint) => bigint {
    return (y: bigint) => this + x + y;
}
export function use(x: bigint): bigint {
    const add = make.call(4n, x);
    return add.call(20n, 3n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 7n;
}`;
const local = `export function use(x: bigint): bigint {
    const add = (y: bigint) => y + x;
    return add(3n);
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x + 3n; }`;
function program(body, claim = "true", producer = "") {
  return producer + `export function use(x: bigint): bigint {
    ${body}
}
function use_ensures(x: bigint, result: bigint): boolean {
    return ${claim};
}`;
}
const producer = factory.slice(0, factory.indexOf("export"));
const programs = [
  [factory, "factory"],
  [factory.replace("add.apply", "make(x).apply"), "factoryBroken"],
  [lexical, "lexical"],
  [local, "local"],
  [program("const a=(y: bigint)=>x+y; x+=3n; return a(7n);", "result === x + 10n")],
  [program("const a=(x: bigint)=>{x*=3n;return x;}; return a(2n)-x;", "result === 6n - x")],
  [program("const a=(y: bigint)=>{x+=y;return x;}; const b=()=>x;return a(2n)+b();",
    "result === 2n * (x + 2n)")],
  [program("return make(x).bind(8n,2n).bind(7n,5n).call(4n);", "result === x + 15n", producer)],
  [program("const a=()=>x; return a.apply(null,[]);", "result === x")],
  [program("const a=(i: bigint)=>x-i; return a.call(undefined,3n);", "result === x - 3n")],
  [program("const a=(v: bigint): bigint => {x+=v;throw x;};return a(3n)+a(7n);")],
  [program("const a=make(x); return a.call(1n,2n,3n) * a.apply(5n,[7n,11n]);",
    "result === (x+6n)*(x+25n)", producer)],
  [program("const p=make(x);const q=make(x); const a=p.call(2n,x,3n);return q.call(0n,1n,0n)-a;",
    "result === -x - 4n", producer)],
  [program("const add=make(x); const f=add.bind(4n); const g=f.bind(9n,x);return g.apply(7n,[x]);",
    "result === 3n * x + 4n", producer)],
  [program("const f=function(this: bigint,a: bigint){x+=this;return a*x;}; return f.call(3n,x);",
    "result === x * (x + 3n)")],
  [program("const f=function(y: bigint){x-=y;return x;};return f(x)+f(1n);", "result === -1n")],
  [program("const a=(v: bigint)=>{x*=v;return x;};return a(2n)*a(3n)+x;",
    "result === 12n*x*x+6n*x")],
  [program("const a=(y: bigint)=>x+y; return a.bind(null,8n).call(7n);", "result === x+8n")],
  [program("const a=(y: bigint)=>x*x+y; return a.apply(undefined,[x]);", "result === x*x-x")],
  [program("let y: bigint = x; const a=()=>y; const b=(v: bigint)=>{y-=v;return y;}; " +
    "return a()+b(5n)+a();", "result === 3n*x - 10n")],
  [program("const a=(y: bigint): bigint => {x*=y;throw x;}; return a.apply(null,[3n]);")],
  [program("const a=function(this: bigint,y: bigint): bigint {throw this+y;}; " +
    "return a.bind(5n).call(3n,x);")],
  [lexical.replace("add.call(20n, 3n)", "add.bind(20n).apply(7n, [3n])")],
  [lexical.replace("return (y: bigint) => this + x + y;",
    "return function (this: bigint, y: bigint) { return this + x + y; };")],
];

function compile(dir) {
  const files = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../closures/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected closure fixture " + fixture);
    }
    const stem = join(dir, "closure-" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

function observe(fn, test, x) {
  let result;
  try {
    result = fn(x);
  } catch (e) {
    if (typeof e !== "bigint") throw e;
    return "!" + e + " false";
  }
  if (typeof result !== "bigint") throw Error("Unexpected result");
  return "=" + result + " " + test(x, result);
}

// The first run uses the original functions. A second copy of the fixed
// fixtures records each actual entry, including lexical this on arrows.
// The trace copy must give the same outcome as the original.
function instrument(js) {
  const log = params => "__trace.push(String(this) + '(' + [" + params + "].join(',') + ')');";
  const withArrows = js.replace(/\(([a-z, ]*)\)\s*=>\s*(\{|[^;{}]+;)/g, (_, args, body) =>
    "(" + args + ") => {" + log(args) + (body === "{" ? "" : "return " + body + "};"));
  const withFunctions = withArrows.replace(/function (?:make)?\(([a-z, ]*)\)\s*\{/g,
    (header, args) => header + log(args));
  return "export const __trace = [];\n" + withFunctions;
}

const magnitude = 2n ** 128n + 1n;
const inputs = [-magnitude, -7n, -2n, 0n, 1n, 2n, 5n, magnitude];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-closure-"));
try {
  const files = compile(dir);
  const modeled = runLean("ClosureCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const expose = "\nexport { use_ensures };\n";
    writeFileSync(stem + ".mjs", js + expose);
    writeFileSync(stem + "-trace.mjs", instrument(js) + expose);
    const original = await import(pathToFileURL(stem + ".mjs"));
    const trace = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      trace.__trace.length = 0;
      const result = observe(original.use, original.use_ensures, x);
      if (observe(trace.use, trace.use_ensures, x) !== result) throw Error("Instrumented output differs");
      actual.push(i + " " + x + " " + result + " " + trace.__trace.join("/"));
    }
  }
  compare(actual, modeled, "compiled closure results, assertions, receivers and argument traces");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
