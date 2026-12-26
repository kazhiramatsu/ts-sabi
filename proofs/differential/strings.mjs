import { runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const cases = new Map();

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
function add(body, helpers = "") {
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
  cases.set(source, expected);
}

const texts = ['""', '"a"', '"abaaba"', '"undefined"', '"\\uD800"', '"\\uDFFF"',
  '"\\uD83D\\uDE00a\\uD83D\\uDE00"', '"\\u0000z\\uDFFF"', '"NaN -Infinity 0 1 true false"'];
const positions = ["undefined", "null", "true", "false", "NaN", "Infinity", "-Infinity",
  "-0", "0", "1", "2", "5", "-1", "-2", "-5", "0.5", "-1.75", "1.9", "-0.99", "1e300",
  "-1e300", "1n", "(1n/0n)"];
const needles = [...texts, '"\\uD83D"', '"\\uDE00"', "null", "true", "false", "undefined",
  "NaN", "Infinity", "-Infinity", "-0", "1", "-2n", "9007199254740991", "(1n/0n)"];
const units = ["charAt", "at", "charCodeAt", "codePointAt"];
const search = ["includes", "startsWith", "endsWith", "indexOf", "lastIndexOf"];
const slice = ["slice", "substring"];
const methods = [...units, ...search, ...slice, "concat"];
const call = (s, op, ...args) => add("return " + s + "." + op + "(" + args.join(",") + ");");
for (const s of texts) {
  for (const op of methods) call(s, op);
  for (const x of positions) {
    for (const op of units) call(s, op, x);
    for (const op of slice) {
      call(s, op, x);
      for (const y of positions) call(s, op, x, y);
    }
  }
  for (const p of needles) {
    call(s, "concat", p);
    call(s, "concat", p, "true", "0n", '"\\uD800"', "NaN");
    for (const op of search) {
      call(s, op, p);
      for (const x of positions) call(s, op, p, x);
    }
  }
}

// A nullish receiver fails before the first argument. A non-callable
// method or a failed conversion can only fail after all arguments.
const others = ["null", "undefined", "(1n/0n)", "(1)", "true", "NaN", "(3n)"];
for (const receiver of [...others, '"x"']) {
  for (const op of methods) {
    call(receiver, op);
    for (const x of ["1n", "(1n/0n)", "(1n+1)"]) {
      call(receiver, op, x);
      call(receiver, op, x, "(1n/0n)");
      call(receiver, op, "3", x, "(1n/0n)");
      call(receiver, op, "undefined", "1", x);
    }
  }
}

// Computed access evaluates its key before GetValue checks the receiver.
for (const receiver of [...texts, ...others]) {
  for (const i of [...positions, "2n", "-1n", "9007199254740992n", "-9007199254740991n", "(1n+1)"]) {
    add("return " + receiver + "[" + i + "];");
    add("return " + receiver + "[" + i + "].charAt(1n/0n);");
  }
}
for (const s of texts) for (const i of positions) {
  add("return (" + s + ".charAt)(" + i + ");");
  add("return " + s + ".charAt(" + i + ").codePointAt(0);");
  add("return " + s + ".slice(" + i + ").charCodeAt(0);");
  add("return " + s + ".substring(" + i + ").length;");
}

// The generated code is passed as ordinary data to the Lean evaluator.
const actual = runLean("Execute.lean", [], [...cases.keys()].join("\n") + "\n");
if (actual.length !== cases.size) throw Error("Lean output length mismatch");
let i = 0, exceptions = 0;
for (const [source, expected] of cases) {
  const answer = actual[i++];
  if (answer !== expected) throw Error(source + "\nLean " + answer + "\nNode " + expected);
  if (answer.endsWith("Error")) exceptions++;
}
console.log("Node " + process.version + " and Lean agreed on " + cases.size +
  " string method and indexing cases including " + exceptions + " exceptions.");
