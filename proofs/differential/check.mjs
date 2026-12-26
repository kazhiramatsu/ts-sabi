import { runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const cases = new Map();
const operators = ["+", "-", "*", "/", "%", "||", "&&", "??", "===", "!==", "==", "!=", "<", "<=", ">", ">="];
const values = ["null", "undefined", "NaN", "Infinity", "-Infinity", "0", "-0", "1", "-2",
  "true", "false", "0n", "-13n", "3n", '""', '"x"', '"3"', '"\\uDFFF"', '"\\uDFFF\\u0000"', '"\\uD800\\uDC00"'];
const numbers = ["1e-323", "5e-324", "-5e-324", "3.0", "-1.05e+20", "1.7976931348623157e308",
  "-1.7976931348623157e308", "-1e-200", "1e-200", "9007199254740993", "9007199254740995",
  "0x0100000000000001", "-9007199254740993", "9007199254740991", "0", "-0", "NaN", "Infinity", "-Infinity", "2", "0.5"];
const integers = ["0n", "-1n", "1n", "3n", "5n", "-7n", "-3n", "123456789101112131415161718192021222324252627282930n",
  "-1999999999999999999999999999999999999999999999999999n", "0x10000000000000000n", "0b1111n", "0o12n"];
const failures = ["(0n / 0n)", "(0n % 0n)", "(1n + 1)", "(false * 1n)"];

function encode(value) {
  if (value === undefined) return "undef";
  if (value === null) return "null";
  if (typeof value === "bigint") return "i:" + value;
  if (typeof value === "boolean") return "b:" + value;
  if (typeof value === "string") return "s:" + value.split("").map(ch => ch.charCodeAt(0)).join(",");
  if (typeof value !== "number") throw Error("Unexpected value");
  if (Number.isNaN(value)) return "n:nan";
  if (Object.is(value, -0)) return "n:-z";
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(Math.abs(value));
  return "n:" + (value < 0 ? "-" : "") + bits.readBigUInt64BE();
}

// This is the only JS execution path. The caller supplies only the closed
// fragments below, never a path, command-line expression or Lean output.
function add(body, helpers = "", partial = false) {
  const source = helpers + "function test(){" + body + "}";
  if (cases.has(source)) return;
  const test = new Function('"use strict";' + source + "return test();");
  let expected;
  try {
    expected = encode(test());
  } catch (error) {
    if (!(error instanceof TypeError || error instanceof RangeError)) throw error;
    expected = error.name;
  }
  cases.set(source, { expected, partial });
}

// Only these coercions may yield 'unsupported'. Any concrete result from
// Lean must still agree with the engine.
function partial(x, op, y) {
  if (["===", "!==", "&&", "||", "??"].includes(op)) return false;
  const tx = x.startsWith('"'), ty = y.startsWith('"');
  const mixed = x.endsWith("n") !== y.endsWith("n");
  if (op === "==" || op === "!=") {
    if ([x, y].some(v => v === "null" || v === "undefined")) return false;
    return tx !== ty || mixed;
  }
  if (tx || ty) return tx !== ty || ["-", "*", "/", "%"].includes(op);
  return mixed && ["<", ">", "<=", ">="].includes(op);
}

for (const list of [values, numbers, integers]) {
  for (const x of list) {
    for (const op of ["-", "!", "typeof"]) add("return " + op + " " + x + ";", "", op === "-" && x.startsWith('"'));
    for (const y of list) for (const op of operators) {
      add("return " + [x, op, y].join(" ") + ";", "", partial(x, op, y));
    }
  }
}

for (const x of [...values, ...failures]) for (const y of failures) {
  for (const op of operators) add("return " + [x, op, y].join(" ") + ";");
  add("return " + x + " ? " + y + " : " + x + ";");
  add("return " + x + " ? " + x + " : " + y + ";");
  add("return f(" + x + "," + y + ");", "function f(x,y){return x;}");
  add("const a = " + x + "; const b = " + y + "; return b;");
  add("if(" + x + ") return " + x + "; return " + y + ";");
}
for (const x of failures) for (const y of failures) {
  add("const a = fun(id(" + x + "),id(" + y + ")); return a;", "const id=x=>x; function fun(a,b){return b;}");
}
for (const x of values) {
  add("return f(" + x + ");", "const f = (x) => x;");
  add("const x = " + x + "; return f(x);", "function f(x){ const y = x; return y; }");
  add("const i = " + x + "; return f(3n);", "function f(i){return i;}");
  add("if (" + x + ") {const x=1; return x;} else {const y=3;return y;}");
}
for (const a of operators) for (const b of operators) {
  if ([a, b].includes("??") && [a, b].some(op => op === "||" || op === "&&")) continue;
  for (const [x, y, z] of [["5n", "3n", "1n"], ["true", "null", "-1"],
      ["false", "false", "true"], ["0n", "1n / 0n", "1n + 1"]]) {
    const left = [x, a, y].join(" "), right = [z, b, y].join(" ");
    // A comparison can feed a Boolean to a mixed BigInt comparison.
    const rel = ["<", ">", "<=", ">="], loose = ["==", "!="];
    const mixed = loose.includes(a) && rel.includes(b) ||
      [...rel, ...loose, "===", "!=="].includes(a) && loose.includes(b) ||
      rel.includes(a) && rel.includes(b);
    add("return " + left + " " + b + " " + z + ";", "", x === "5n" && mixed);
    add("return " + left + " ? 1 : " + right + ";");
    add("return false ? " + left + " : " + right + ";");
  }
}

// The generated code is passed as ordinary data to the Lean evaluator.
const actual = runLean("Execute.lean", [], [...cases.keys()].join("\n") + "\n");
if (actual.length !== cases.size) throw Error("Lean output length mismatch");
let i = 0, unsupported = 0, exceptions = 0;
for (const [source, { expected, partial }] of cases) {
  const answer = actual[i++];
  if (answer === "unsupported" && partial) unsupported++;
  else if (answer !== expected) throw Error(source + "\nLean " + answer + "\nNode " + expected);
  else if (answer.endsWith("Error")) exceptions++;
}
console.log("Node " + process.version + " and Lean agreed on " + (cases.size - unsupported) +
  " cases including " + exceptions + " exceptions. Unsupported cases: " + unsupported + ".");
