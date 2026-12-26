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

const atoms = ["null", "undefined", "1", "false", "2n", "NaN", "-0", "Infinity", "'a'",
  "(1n / 0n)", "(1n + 1)"];
for (const x of atoms) for (const y of atoms) {
  add("return " + x + "," + y + ";");
  add("const k = (" + x + "," + y + "); return k;");
  add("return typeof (" + x + "," + y + ");");
  add("return Object.is((" + x + "," + y + ")," + y + ");");
  add("return Boolean(" + x + "," + y + ");");
  add("if (" + x + "," + y + ") return 1n; return 2n;");
  add("return (" + x + "," + y + ").at(0);");
  if (y !== "'a'") add("return 'ab'[" + x + "," + y + "];");
  for (const z of atoms) {
    add("return " + x + "," + y + "," + z + ";");
    add("return (" + x + "," + y + ") ? " + z + " : " + x + ";");
    add("return " + x + " ? " + y + " : " + z + "," + x + ";");
    add("return (" + x + ", (" + y + "," + z + "));");
    add("return last((" + x + "," + y + ")," + z + ");", "function last(a,b){return b;}");
    add("if (" + x + ") return " + y + "," + z + "; else return " + z + "," + y + ";");
  }
}

const tick = String.fromCharCode(96);
const texts = ["", "text", "😀", "\\uD800", "\\uDFFF", "\\x41", "\\u{1F600}", "\\n", "\\t",
  "\\0", "\\$", "\\" + tick, "\\$" + "{no}", "'\"", "/", "/*", "//", "a}"];
const template = (...parts) => tick + parts.join("") + tick;
const hole = x => "$" + "{" + x + "}";
const more = [...atoms, "true", "-27n", "3", "'" + tick + "'", "'}'", "'{'", "'\\uDFFF'",
  "(1, 'ok')", "Boolean(1n)", "(0/0)", "Math.max()", "Object.is(0, -0)"];
for (const s of texts) {
  add("return " + template(s) + ";");
  add("return " + template(s) + ".length;");
  for (const x of more) {
    const t = template(s, hole(x), s);
    add("return " + t + ";");
    add("return " + t + ".charAt(-0);");
    add("return typeof " + t + ";");
    add("return Boolean(" + t + ");");
    add("return false ? 'x' : " + t + ";");
    add("return " + t + " === " + t + ";");
    add("return " + template(s, hole(x), s, hole("1n / 0n"), s) + ";");
    add("return " + template(s, hole("1n / 0n"), s, hole(x), s) + ";");
  }
}
for (const x of atoms) for (const y of atoms) for (const z of atoms) {
  const t = template(hole(x), ":", hole(y), hole(z));
  add("return " + t + ";");
  add("const s = " + t + "; return s;");
  add("return " + template(hole(x + "," + y), hole(z)) + ";");
  add("return " + template(hole("f(" + x + "," + y + ")"), hole(z)) + ";",
    "function f(a,b){return a;}");
}
for (const s of texts) for (const p of texts) add("return " + template(s) + " + " + template(p) + ";");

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
  " sequence and template cases including " + exceptions + " exceptions.");
