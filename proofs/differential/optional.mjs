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

const bases = ["null", "undefined", "true", "false", "NaN", "(0)", "(1n)", '""', '"a"', '"aba"',
  '"\\uD83D\\uDE00"', '"\\uD800"', "(1n / 0n)", "(1n + 1)"];
const args = ["0", "-0", "1", "-1", "3", "0.5", "null", "undefined", "NaN", "Infinity", "1n",
  "(1n / 0n)", "(1n + 1)", "null?.length"];
const methods = ["at", "charAt", "charCodeAt", "codePointAt", "slice", "substring"];
const search = ["includes", "startsWith", "endsWith", "indexOf", "lastIndexOf", "concat"];
const forms = (s, method, a) => [
  s + "?." + method + "(" + a + ")",
  s + "." + method + "?.(" + a + ")",
  s + "?." + method + "?.(" + a + ")",
  "(" + s + "." + method + ")?.(" + a + ")"
];
for (const s of bases) {
  add("return " + s + "?.length;");
  add("return " + s + "?.length ?? 0;");
  add("return " + s + "?.length?.length;");
  for (const i of args) {
    const indexed = s + "?.[" + i + "]";
    for (const member of [indexed, s + "?.at(" + i + ")", s + "?.charAt(" + i + ")"]) {
      add("return " + member + ";");
      add("return " + member + ".length;");
      add("return " + member + "?.length;");
      add("return (" + member + ").length;");
      add("return (" + member + ")?.length;");
      add("return " + member + "?.at(1n/0n);");
      add("return " + member + ".at?.(1n/0n);");
      add("return " + member + "?.[1n/0n];");
      add("return " + member + " ?? 'none';");
    }
    for (const method of methods) {
      for (const expression of forms(s, method, i)) add("return " + expression + ";");
    }
    for (const method of search) {
      const argument = method === "concat" ? (i === "0.5" ? "10" : i) : "'a', " + i;
      for (const expression of forms(s, method, argument)) add("return " + expression + ";");
    }
  }
  add("return id(" + s + ")?.at(id(1n / 0n));", "function id(x){return x;}");
  add("return " + s + "?.at((null?.at(1n / 0n),0))?.length;");
  add("return " + s + "?.at(true ? 1 : 0)?.charCodeAt(0);");
  add("return " + s + "?.[0]?.at?.(0)?.length ?? 5;");
}
for (const left of bases) for (const right of bases) {
  add("return " + left + "?.at(" + right + "?.length)?.length;");
  add("return " + left + "?.[" + right + "?.length]?.length;");
  add("return " + left + "?.at(" + right + "?.at(0)?.length)?.at(0);");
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
  " optional chain cases including " + exceptions + " exceptions.");
